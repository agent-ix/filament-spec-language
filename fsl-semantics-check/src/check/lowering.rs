// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-092 and FR-093: the checked semantic graph of a package's
//! `Value`-family functions, and every node's key.
//!
//! `check` mints node keys at E3 (ADR-011 §2.2, FB-13), and each key hashes
//! its lowered body, so `check` lowers before it keys. [`Lowering`] turns
//! each checked function (its parameters, its checked body and measure and
//! its declared result type) into FR-322 nodes:
//!
//! - one type node per checked `ValueType` (FR-092 "Type nodes");
//! - one parameter node per binder (FR-092 "Parameter nodes");
//! - one node per checked expression, except a local read, which is a
//!   `reference` to its binder's parameter node (FR-093 "One node per
//!   checked expression"), with the operator, catalogued operation, member,
//!   mode, laws, leaves and arguments of FR-093's application table;
//! - one function node whose body references its parameters, its body's
//!   root node and its measure's (FR-092 "Function nodes").
//!
//! Every node is identified by its admitted structural `NodeKey`; lowering never
//! hashes content to identify a node. Recursive functions and records form
//! recursion groups (FR-092 "Recursion groups"). The text law is
//! FSL's own text profile; the protocol law is the profile the unit's header
//! selected, and a protocol node with none refuses
//! (`missing_declaration`/`missing-selection`).
//!
//! FR-094 keys the rest (`model`): the model declaration nodes a
//! `Reference<T>` or a model row's member names, the `Reference<T>` and
//! `Population<T>[N]` type nodes, a clause function's `ModelOwner` and
//! `clause` binding, and quantity type nodes. `check` records each model
//! declaration node it keys in the model correspondence.

use super::refusal::internal::semantic_key as fault;
use filament_checked::key::DeclarationKey;
use filament_checked::node::{
    Arithmetic, AuthoredBound, CaseArm, CheckedLiteral, Connective, EndSide,
    IntegerDivisionOperator, NodeKind, OrderedKind, RecordField, RecordSlot, Visit,
};
use ix_trace_rs::implements;
use std::collections::{hash_map, BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::ops::ControlFlow;

use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug, With};

use super::stage_exec::StageExec;
use filament_exact::{
    ArithmeticOperator, Bounds, CardinalityBound, CollectionKind, CollectionType, DecimalType,
    EffectiveId, Identifier, Integer, MapType, NodeKey, OrderingOperator,
    Origin as OccurrenceOrigin, Presence, Stop, StorageBudget, TextProfile, Value, ValueType,
};

use super::check::{EnumBinding, Scope};
use super::claims::BinderSite;
use super::family::{DeclarationOccurrences, OccurrenceRole};
use super::ir::DispatchProducerDecision;
use super::ir::EqualityProducerData;
use super::node_key::{
    AggregateTerm, Binding, BindingValue, BodyTerm, GroupMember, GroupTerm, LeafTerm, MemberTerm,
    TupleMember, TupleTerm,
};
use super::node_key::{
    LawRole, LeafSegment, LiteralValue, NodeKeyRefusal, NodeTag, Operation, OperationLaw,
    OperationLeaf, OperationMode, Owner, SourceOwner,
};
use super::node_key::{NodeRef, PlaceholderId};
use super::refusal::{
    CheckCause, CheckingLimitKind, CheckingStage, KeyFault, SemanticCheckRefusal, StageLimitCause,
};
use crate::value::definition::{DefinitionReference, DefinitionRole};
use crate::value::member::Member;
use crate::value::nominal_payload::{EnumPayload, NominalPayload};
use filament_checked::model::correspondence::ModelCorrespondence;
use filament_checked::model::dispatch::DispatchTable;
use filament_checked::model::semantic_graph::Operator;
use filament_checked::node::NodeId;
use filament_checked::node::Slot;
use filament_checked::CheckedNode;
use filament_semantic_value::declaration::{
    CompositeShape, EqualityOperand, EqualityOperator, FieldDeclaration, FieldRef, TypeEnvironment,
    UnionMemberDeclaration,
};
use filament_semantic_value::enumeration::EnumValue;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::quantity::UnitTable;

mod abstraction;
mod extension;
mod hybrid;
mod hyper;
mod model;
mod probabilistic;
pub(crate) use probabilistic::LoweredReward;
pub(crate) use timed_clause::ClaimConstraint;
mod protocol;
mod refinement_rows;
mod state;
mod state_graph;
mod state_transition;
mod synthesis;
mod temporal;
mod terminal;
mod timed_clause;
mod type_invariant;
pub(crate) mod use_capture;

use use_capture::{CapturedLeaf, CapturedMember};

pub use crate::model::clock_reference::PlaceRow;
pub(crate) use extension::ExtensionFormInput;
pub(crate) use hybrid::{
    hybrid_location, hybrid_site, HybridClaimInput, HybridModelInput, HybridSite,
    LoweredHybridClaim,
};
pub(crate) use hyper::{
    finish_step_relation, FiniteHyperClauseInput, HyperClauseInput, LoweredFiniteHyperClause,
    LoweredHyperClause, LoweredStepRelation, StepRelationInput,
};
pub(crate) use model::ParentSlotFailure;
pub(crate) use model::{
    bound_origin, clock_type_identity, equivalence_origin, quantity_origin, strictly_below,
    QuantityKind, SourceClockLayout, SourceClockPlace,
};
pub use model::{
    clock_field_member_type, collection_kind, model_root_key, source_object_owner_chain,
    AdmittedModel, DeclaringForm, ForeignView, ModelAdmissionFailure, ModelClause,
    SelectedModelUnion, SelectedModelUnionCase, SelectedModelUnionPayload, SourceClockEntry,
    SourceClockMembers,
};
pub(crate) use model::{
    model_node_content, population_node_content, SelectedModelEnumDeclaration,
    SelectedModelEnumMember, SelectedOperationMember,
};
pub(crate) use protocol::{
    compensation_origin, declaration_origin, protocol_location, AdmittedProtocolMembers,
    AttemptNodes, CompensationNodes, ProtocolInput,
};
pub use protocol::{protocol_site, write_protocol_site, ProtocolSite, RelatedSide};
pub(crate) use state::{
    protocol_attempt_operation_location, protocol_attempt_operation_site,
    state_clause_name_location, state_clause_name_site, state_operation_location,
    state_operation_site, AnchorInput, AttemptInput, LoweredAttempt, LoweredClause,
    OperationBinding, StateClauseInput,
};
pub(crate) use state_graph::{LoweredStateGraphClaim, StateGraphClaimInput};
pub(crate) use state_transition::TransitionClause;
pub(crate) use synthesis::{
    synthesis_location, synthesis_objective_location, synthesis_owner_declaration,
    synthesis_satisfies_location, synthesis_site_declaration,
};
pub(crate) use temporal::{
    temporal_location, temporal_site, AggregatePart, LoweredTemporalClause, TemporalClauseInput,
    TemporalSite,
};
pub(crate) use terminal::{terminal_location, terminal_site, TerminalInput, TerminalSite};
pub(crate) use timed_clause::TimedClauseInput;
pub use type_invariant::type_invariant_site;
pub(crate) use type_invariant::{
    is_type_invariant_expression_site, type_invariant_expression_location,
    type_invariant_expression_site,
};

/// A node's place in its recursion group (FR-092 "Recursion groups"): the
/// node's ordinal and the number of the group's nodes.
/// FR-093's emission writes a group's nodes in ordinal order.
#[derive(Clone, Eq, PartialEq)]
pub struct NodeRecursion {
    ordinal: usize,
    size: usize,
    members: std::sync::Arc<[NodeKey]>,
}

impl DebugWith for NodeRecursion {
    #[implements("NFR-011-AC-2")]
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, _: &DebugTable) -> std::fmt::Result {
        // The group's keys are its members' own to print: printing them at
        // every member is quadratic in the group.
        f.debug_struct("NodeRecursion")
            .field("ordinal", &self.ordinal)
            .field("size", &self.size)
            .finish_non_exhaustive()
    }
}

impl std::fmt::Debug for NodeRecursion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl NodeRecursion {
    /// The node's ordinal: its rank in the group order.
    pub fn ordinal(&self) -> usize {
        self.ordinal
    }

    /// The number of the group's nodes.
    pub fn size(&self) -> usize {
        self.size
    }

    /// The group's members as admitted keys, in group (ordinal) order. The
    /// node's own key is `members()[ordinal()]`.
    pub fn members(&self) -> &[NodeKey] {
        &self.members
    }

    /// The group's anchor: its first member's key. Producer-assigned and
    /// structural; every member of one group reports the same anchor, so it
    /// is the shared `recursion_group` label when rendered as text.
    pub fn anchor(&self) -> &NodeKey {
        &self.members[0]
    }
}

/// One lowered, keyed node of the checked semantic graph.
#[derive(Eq, PartialEq)]
pub struct SemanticNode {
    key: NodeKey,
    recursion: Option<NodeRecursion>,
    nominal: Option<NominalPayload>,
    /// Outside every recursion group, the content [`Self::key`] keys; a
    /// group member's names its group's members by their keys.
    content: NodeContent,
}

impl DebugWith for SemanticNode {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("SemanticNode")
            .field("key", &NodeKeyDebug(&self.key, table))
            .field("recursion", &With(&self.recursion, table))
            .field("nominal", &With(&self.nominal, table))
            .field("content", &With(&self.content, table))
            .finish()
    }
}

impl std::fmt::Debug for SemanticNode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl SemanticNode {
    /// The `correspondence`/`abstraction_relation` node of `term` under its
    /// admitted structural `key` (FSpec FR-451).
    pub(super) fn abstraction_relation(
        key: NodeKey,
        term: super::node_key::AbstractionTerm,
    ) -> Self {
        Self::declared(
            key,
            NodeContent {
                owner_model: None,
                node_tag: NodeTag::Correspondence,
                semantic_form: "abstraction_relation",
                semantic_type: None,
                declaration: None,
                owner: None,
                body: BodyTerm::Abstraction(term),
            },
        )
    }

    /// The `correspondence`/`implementation_guarantee` node of `term` under
    /// its admitted structural `key` (FSpec FR-490).
    pub(super) fn implementation_guarantee(
        key: NodeKey,
        term: super::node_key::ImplementationGuaranteeTerm,
    ) -> Self {
        Self::declared(
            key,
            NodeContent {
                owner_model: None,
                node_tag: NodeTag::Correspondence,
                semantic_form: "implementation_guarantee",
                semantic_type: None,
                declaration: None,
                owner: None,
                body: BodyTerm::ImplementationGuarantee(term),
            },
        )
    }

    /// The `correspondence`/`component_composition` node of `term` under its
    /// admitted structural `key` (FSpec FR-491); a `name` that is not an
    /// identifier declares no name.
    pub(super) fn component_composition(
        key: NodeKey,
        name: &str,
        owner: SourceOwner,
        term: super::node_key::CompositionTerm,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<Self, filament_exact::Stop> {
        let declaration = if filament_exact::is_identifier(name, exact.bounds(), exact.storage())? {
            Some(vec![Identifier::construct(
                name.to_owned(),
                exact.bounds(),
                exact.storage(),
            )?])
        } else {
            None
        };
        Ok(Self::declared(
            key,
            NodeContent {
                owner_model: None,
                node_tag: NodeTag::Correspondence,
                semantic_form: "component_composition",
                semantic_type: None,
                declaration,
                owner: Some(Owner::Source(owner)),
                body: BodyTerm::Composition(term),
            },
        ))
    }
    /// A declared node under its admitted structural `key`, outside every
    /// recursion group.
    pub(super) fn declared(key: NodeKey, content: NodeContent) -> Self {
        Self {
            key,
            recursion: None,
            nominal: None,
            content,
        }
    }

    /// The node's structural `NodeKey`.
    pub fn key(&self) -> NodeKey {
        self.key.clone()
    }

    /// The node's FR-322 `node_tag`.
    pub fn node_tag(&self) -> NodeTag {
        self.content.node_tag
    }

    /// The node's FR-322 `semantic_form`.
    pub fn semantic_form(&self) -> &'static str {
        self.content.semantic_form
    }

    /// The node's semantic type, or `None` for a self-typed node.
    pub fn semantic_type(&self) -> Option<NodeKey> {
        self.content
            .semantic_type
            .as_ref()
            .and_then(NodeRef::admitted)
            .cloned()
    }

    /// The node's `declaration.qualified_name`, when it declares.
    pub fn declaration(&self) -> Option<&[Identifier]> {
        self.content.declaration.as_deref()
    }

    /// The node's owner: a declared node's `SourceOwner`, a model-owned
    /// node's `ModelOwner`.
    pub fn owner(&self) -> Option<&Owner> {
        self.content.owner.as_ref()
    }

    /// FSpec FR-464's `owner_model`: the exact model declaration node a
    /// `protocol_clause` node is declared over; `None` for every other node.
    pub fn owner_model(&self) -> Option<NodeKey> {
        self.content.owner_model.clone()
    }

    /// The facts a nominal declaration node carries beyond its key (an
    /// enum's ordering and cases, a dimension's terms, a unit's dimension,
    /// target and conversion); `None` for every other node.
    pub fn nominal_payload(&self) -> Option<&NominalPayload> {
        self.nominal.as_ref()
    }

    /// The node's recursion group, when it is in one.
    pub fn recursion(&self) -> Option<&NodeRecursion> {
        self.recursion.as_ref()
    }

    /// The node's FR-322 body. A reference to a member of the node's own
    /// recursion group names that member's key.
    pub fn body(&self) -> &BodyTerm {
        &self.content.body
    }

    /// FSpec FR-440 "Record type node": a record type node's bindings in
    /// declared order, each as its binding name and the node its reference
    /// names (through the `optional` group of an optional field). `None` for
    /// every node whose body is not that shape.
    pub fn record_member_nodes(&self) -> Option<Vec<(&str, NodeKey)>> {
        if self.content.node_tag != NodeTag::CompositeType {
            return None;
        }
        let BodyTerm::Aggregate(AggregateTerm { members, .. }) = &self.content.body else {
            return None;
        };
        members
            .iter()
            .map(|member| {
                let MemberTerm::Binding(Binding { name, value, .. }) = member else {
                    return None;
                };
                let leaf = match value {
                    BindingValue::Leaf(leaf) => leaf,
                    BindingValue::Group(group) => match group.members.as_slice() {
                        [GroupMember::Binding(Binding { value: leaf, .. })] => leaf,
                        _ => return None,
                    },
                    BindingValue::Tuple(_)
                    | BindingValue::Aggregate(_)
                    | BindingValue::ExecutionPoint(_) => return None,
                };
                Some((name.as_str(), leaf.reference_target()?.admitted().cloned()?))
            })
            .collect()
    }

    /// The effective field bindings of a source object type, each with the
    /// exact checked target and optional-group shape used by FR-569's row.
    #[ix_trace_rs::string_edge]
    pub fn source_object_member_nodes(&self) -> Option<Vec<(&str, NodeKey, bool)>> {
        if self.node_tag() != NodeTag::Model || self.semantic_form() != "object_type" {
            return None;
        }
        let BodyTerm::Aggregate(AggregateTerm { members, .. }) = &self.content.body else {
            return None;
        };
        members
            .iter()
            .map(|member| {
                let MemberTerm::Binding(Binding { name, value, .. }) = member else {
                    return None;
                };
                let (leaf, optional) = match value {
                    BindingValue::Leaf(leaf) => (leaf, false),
                    BindingValue::Aggregate(aggregate) => {
                        let [MemberTerm::Binding(Binding { name, value, .. })] =
                            aggregate.members.as_slice()
                        else {
                            return None;
                        };
                        if name != "optional" {
                            return None;
                        }
                        let BindingValue::Leaf(leaf) = value else {
                            return None;
                        };
                        (leaf, true)
                    }
                    BindingValue::Group(_)
                    | BindingValue::Tuple(_)
                    | BindingValue::ExecutionPoint(_) => return None,
                };
                Some((
                    name.as_str(),
                    leaf.reference_target()?.admitted().cloned()?,
                    optional,
                ))
            })
            .collect()
    }

    /// FSpec FR-440 "Tuple type node": a tuple type node's positions in
    /// declared order, each as the node its bare reference names. `None` for
    /// every node whose body is not that shape: a record's members are
    /// bindings and a union's are groups, so neither reads as a tuple.
    pub fn tuple_position_nodes(&self) -> Option<Vec<NodeKey>> {
        if self.content.node_tag != NodeTag::CompositeType {
            return None;
        }
        let BodyTerm::Aggregate(AggregateTerm { members, .. }) = &self.content.body else {
            return None;
        };
        members
            .iter()
            .map(|member| match member {
                MemberTerm::Leaf(leaf) => leaf.reference_target()?.admitted().cloned(),
                MemberTerm::Binding(_) | MemberTerm::Group(_) => None,
            })
            .collect()
    }

    /// FR-092 "Function nodes": a function node's body expression node, read
    /// from its `body` binding. `None` for every node that is not a function
    /// node and for a function node whose body is not a keyed reference.
    pub fn function_body(&self) -> Option<NodeKey> {
        if self.content.node_tag != NodeTag::Function {
            return None;
        }
        let BodyTerm::Aggregate(AggregateTerm { members, .. }) = &self.content.body else {
            return None;
        };
        // The body binding follows the parameters binding, which is first
        // (`function_parameters` reads it positionally for the same reason).
        let MemberTerm::Binding(Binding {
            value: BindingValue::Leaf(leaf),
            ..
        }) = members.get(1)?
        else {
            return None;
        };
        leaf.reference_target()?.admitted().cloned()
    }

    /// FSpec FR-322 "Derived type forms": a `composite_type`/`map` node's key
    /// then value type nodes, read from its `key` and `value` bindings in that
    /// order. `None` for every node whose body is not that shape.
    pub fn map_operand_nodes(&self) -> Option<Vec<NodeKey>> {
        let bindings = self.record_member_nodes()?;
        match bindings.as_slice() {
            [("key", _), ("value", _)] => {
                Some(bindings.into_iter().map(|(_, node)| node).collect())
            }
            _ => None,
        }
    }

    /// FSpec FR-440 "Union type node": a union type node's members in
    /// declared order, each as its name and the payload type nodes its
    /// `Group` of references names in position order. `None` for every node
    /// whose body is not that shape: a record's bindings hold leaves and a
    /// tuple's members are bare references, so neither reads as a union.
    pub fn union_member_payload_nodes(&self) -> Option<Vec<(&str, Vec<NodeKey>)>> {
        if self.content.node_tag != NodeTag::CompositeType {
            return None;
        }
        let BodyTerm::Aggregate(AggregateTerm { members, .. }) = &self.content.body else {
            return None;
        };
        members
            .iter()
            .map(|member| {
                let MemberTerm::Binding(Binding {
                    name,
                    value: BindingValue::Group(payload),
                    ..
                }) = member
                else {
                    return None;
                };
                let nodes = payload
                    .members
                    .iter()
                    .map(|position| match position {
                        GroupMember::Leaf(LeafTerm::Reference { target }) => {
                            target.admitted().cloned()
                        }
                        GroupMember::Leaf(_) | GroupMember::Binding(_) => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some((name.as_str(), nodes))
            })
            .collect()
    }

    /// FR-092 "Function nodes": a function node's parameter nodes, in
    /// declared parameter order, read from its `parameters` binding. `None`
    /// for every node that is not a function node. The replay executor
    /// joins arguments keyed by parameter node id to parameter positions
    /// through this (ADR-013 O-25, C-11).
    pub fn function_parameters(&self) -> Option<Vec<NodeKey>> {
        if self.content.node_tag != NodeTag::Function {
            return None;
        }
        let BodyTerm::Aggregate(AggregateTerm { members, .. }) = &self.content.body else {
            return None;
        };
        // FR-092 "Function nodes": the parameters binding is first among a
        // function node's members (`lowering`'s own emitter always pushes it
        // before `body`/`decreases`), so this reads it positionally rather
        // than re-deriving the role by comparing the binding's name.
        let MemberTerm::Binding(Binding {
            value: BindingValue::Group(parameters),
            ..
        }) = members.first()?
        else {
            return None;
        };
        parameters
            .members
            .iter()
            .map(|member| match member {
                GroupMember::Leaf(LeafTerm::Reference { target }) => target.admitted().cloned(),
                GroupMember::Leaf(_) | GroupMember::Binding(_) => None,
            })
            .collect()
    }
}

/// The name of the binding a function node's body holds its parameter
/// nodes under, first among its members (FR-092 "Function nodes").
const FUNCTION_PARAMETERS: &str = "parameters";

/// The name of the binding a function node's body holds its body expression
/// under (FR-092 "Function nodes").
const FUNCTION_BODY: &str = "body";

/// The admitted facts of one lowered source-owned enum declaration
/// (FR-092 "Source enum identity rows").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceEnumDeclaration {
    /// The declaring source's owner.
    pub owner: SourceOwner,
    /// The declaration's qualified segments in that source.
    pub qualified_declaration: Vec<Box<str>>,
}

/// The admitted facts of one lowered source-owned enum member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceEnumMember {
    /// The member's enum declaration node key.
    pub declaration_key: NodeKey,
    /// The exact case name.
    pub case: Box<str>,
}

/// One lowered collection type node: the checker's collection type and the
/// nodes that make it up (FR-092 "Source collection rows"). A bounded
/// collection's `node` is its `collection_bounds` domain over `base`; an
/// unbounded one is `base` itself.
#[derive(Debug, Eq, PartialEq)]
pub struct SourceCollection {
    /// The checker's `ValueType::Collection` the node was built from.
    pub value_type: ValueType,
    /// The collection composite node holding the element reference.
    pub base: NodeKey,
    /// The element type node the base references; a map's value type node.
    pub element: NodeKey,
    /// A map's key type node, which its base references before the value;
    /// `None` for every other collection.
    pub key: Option<NodeKey>,
}

/// A collection's nodes as lowering built them, possibly still placeholders.
struct CollectionFact {
    node: NodeRef,
    base: NodeRef,
    element: NodeRef,
    key: Option<NodeRef>,
    value_type: ValueType,
}

/// The checked semantic graph: every lowered node by key.
///
/// Nodes are held by hash, so a lookup costs a key's hash and, for the
/// same stored key, a pointer comparison, whatever its depth. Lowering adds
/// nodes unranked and ranks the ascending key order [`Self::nodes`] reads
/// once, when it finishes (`super::key_order`): a deep key chain is never
/// compared position by position.
#[derive(Default)]
pub struct SemanticGraph {
    nodes: HashMap<NodeKey, SemanticNode>,
    /// Checked interval type nodes retained even when a division application
    /// itself lowers at the catalog's Integer result type.
    integer_intervals: HashMap<filament_exact::IntegerInterval, NodeKey>,
    /// Selected model operation identities keyed by their lowered anchor.
    selected_operation_members: BTreeMap<NodeKey, model::SelectedOperationMember>,
    /// Original argument declarations, in checked signature order, keyed by their operation.
    operation_arguments: OperationArgumentSites,
    /// Selected model enum declarations keyed by their lowered declaration.
    selected_model_enum_declarations: BTreeMap<NodeKey, SelectedModelEnumDeclaration>,
    /// Selected model enum members keyed by their lowered member node.
    selected_model_enum_members: BTreeMap<NodeKey, SelectedModelEnumMember>,
    /// Selected model unions (payload-bearing variant types) keyed by their
    /// lowered declaration.
    selected_model_unions: BTreeMap<NodeKey, SelectedModelUnion>,
    /// Source-owned enum declarations keyed by their lowered declaration.
    source_enum_declarations: BTreeMap<NodeKey, SourceEnumDeclaration>,
    /// Source-owned enum members keyed by their lowered member node.
    source_enum_members: BTreeMap<NodeKey, SourceEnumMember>,
    /// Each declared composite's final node key by its declaration key
    /// (FR-092 "Source record identity rows"), set when lowering finishes.
    composite_nodes: BTreeMap<NodeKey, NodeKey>,
    /// Each lowered collection type's facts by its final node, set when
    /// lowering finishes.
    collection_nodes: BTreeMap<NodeKey, SourceCollection>,
    /// Checked clock places that a `size` application reads live.
    clock_size_places: BTreeSet<NodeKey>,
    /// `nodes`' keys ascending, once ranked.
    order: Vec<NodeKey>,
}

#[derive(Debug)]
struct OperationArgumentOccurrences {
    declarations: Vec<(NodeKey, OccurrenceOrigin)>,
    _storage: filament_exact::StorageLease,
}

/// Original checked operation arguments retained with an in-memory source emission.
#[derive(Clone, Debug, Default)]
pub struct OperationArgumentSites(
    std::sync::Arc<BTreeMap<NodeKey, std::sync::Arc<OperationArgumentOccurrences>>>,
);

impl OperationArgumentSites {
    /// Whether this source check retained any bound operation argument sites.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The original argument declarations, in the checked operation signature order.
    pub fn arguments(&self, operation: &NodeKey) -> Option<&[(NodeKey, OccurrenceOrigin)]> {
        self.0
            .get(operation)
            .map(|arguments| arguments.declarations.as_slice())
    }
}

impl DebugWith for SemanticGraph {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, table: &DebugTable) -> fmt::Result {
        struct Ordered<'g>(&'g SemanticGraph, &'g DebugTable);
        impl fmt::Debug for Ordered<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_map()
                    .entries(
                        self.0
                            .nodes()
                            .map(|node| (NodeKeyDebug(&node.key, self.1), With(node, self.1))),
                    )
                    .finish()
            }
        }
        f.debug_struct("SemanticGraph")
            .field("nodes", &Ordered(self, table))
            .finish()
    }
}

impl fmt::Debug for SemanticGraph {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        standalone(f, self)
    }
}

impl SemanticNode {
    /// This node copied under `bounds` and `storage`.
    fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            key: self.key.clone(),
            recursion: self.recursion.clone(),
            nominal: self
                .nominal
                .as_ref()
                .map(|nominal| nominal.checked_copy(bounds, storage))
                .transpose()?,
            content: self.content.clone(),
        })
    }
}

impl SourceCollection {
    /// These facts copied under `bounds` and `storage`.
    fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            value_type: self.value_type.checked_copy(bounds, storage)?,
            base: self.base.clone(),
            element: self.element.clone(),
            key: self.key.clone(),
        })
    }
}

/// An empty hash map with room for `count` entries, or the allocation stop.
fn hash_map_for<K: Eq + std::hash::Hash, V>(count: usize) -> Result<HashMap<K, V>, Stop> {
    let mut map = HashMap::new();
    map.try_reserve(count).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: count.saturating_mul(std::mem::size_of::<(K, V)>()),
        })
    })?;
    Ok(map)
}

impl SemanticGraph {
    /// This graph copied under `bounds` and `storage`: every node, its
    /// retained types and the ranked order.
    ///
    /// # Errors
    ///
    /// The [`Stop`] of a copy.
    pub(crate) fn checked_copy(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut nodes = hash_map_for(self.nodes.len())?;
        for (key, node) in &self.nodes {
            bounds.poll()?;
            nodes.insert(key.clone(), node.checked_copy(bounds, storage)?);
        }
        #[allow(clippy::mutable_key_type)] // the lazy BigInt image enters neither Hash nor Eq
        let mut integer_intervals = hash_map_for(self.integer_intervals.len())?;
        for (interval, key) in &self.integer_intervals {
            integer_intervals.insert(interval.checked_copy(bounds, storage)?, key.clone());
        }
        let mut selected_model_unions = BTreeMap::new();
        for (key, union) in &self.selected_model_unions {
            selected_model_unions.insert(key.clone(), union.checked_copy(bounds, storage)?);
        }
        let mut collection_nodes = BTreeMap::new();
        for (key, collection) in &self.collection_nodes {
            collection_nodes.insert(key.clone(), collection.checked_copy(bounds, storage)?);
        }
        Ok(Self {
            nodes,
            integer_intervals,
            selected_operation_members: self.selected_operation_members.clone(),
            operation_arguments: self.operation_arguments.clone(),
            selected_model_enum_declarations: self.selected_model_enum_declarations.clone(),
            selected_model_enum_members: self.selected_model_enum_members.clone(),
            selected_model_unions,
            source_enum_declarations: self.source_enum_declarations.clone(),
            source_enum_members: self.source_enum_members.clone(),
            composite_nodes: self.composite_nodes.clone(),
            collection_nodes,
            clock_size_places: self.clock_size_places.clone(),
            order: self.order.clone(),
        })
    }

    fn replace_declared_node(&mut self, key: NodeKey, content: NodeContent) {
        self.nodes
            .insert(key.clone(), SemanticNode::declared(key, content));
    }

    pub(crate) fn integer_interval_node(
        &self,
        interval: &filament_exact::IntegerInterval,
    ) -> Option<NodeKey> {
        self.integer_intervals.get(interval).cloned()
    }
    /// The selected model operation rows associated with lowered anchors.
    pub fn selected_operation_members(
        &self,
    ) -> impl Iterator<Item = (&NodeKey, &SelectedOperationMember)> {
        self.selected_operation_members.iter()
    }

    /// The binding operation and its original argument declarations in signature order.
    pub const fn operation_argument_occurrences(&self) -> &OperationArgumentSites {
        &self.operation_arguments
    }

    pub(crate) fn select_operation_member(
        &mut self,
        anchor: NodeKey,
        member: SelectedOperationMember,
    ) {
        self.selected_operation_members.insert(anchor, member);
    }

    /// The selected model enum declarations associated with lowered nodes.
    pub fn selected_model_enum_declarations(
        &self,
    ) -> impl Iterator<Item = (&NodeKey, &SelectedModelEnumDeclaration)> {
        self.selected_model_enum_declarations.iter()
    }

    /// The selected model enum members associated with lowered nodes.
    pub fn selected_model_enum_members(
        &self,
    ) -> impl Iterator<Item = (&NodeKey, &SelectedModelEnumMember)> {
        self.selected_model_enum_members.iter()
    }

    pub(crate) fn select_model_enum_declaration(
        &mut self,
        declaration: NodeKey,
        selected: SelectedModelEnumDeclaration,
    ) {
        self.selected_model_enum_declarations
            .insert(declaration, selected);
    }

    pub(crate) fn select_model_enum_member(
        &mut self,
        member: NodeKey,
        selected: SelectedModelEnumMember,
    ) {
        self.selected_model_enum_members.insert(member, selected);
    }

    /// The selected model unions associated with lowered declaration nodes.
    pub fn selected_model_unions(&self) -> impl Iterator<Item = (&NodeKey, &SelectedModelUnion)> {
        self.selected_model_unions.iter()
    }

    pub(crate) fn select_model_union(
        &mut self,
        declaration: NodeKey,
        selected: SelectedModelUnion,
    ) {
        self.selected_model_unions.insert(declaration, selected);
    }

    /// The source-owned enum declarations associated with lowered nodes
    /// (FR-092 "Source enum identity rows").
    pub fn source_enum_declarations(
        &self,
    ) -> impl Iterator<Item = (&NodeKey, &SourceEnumDeclaration)> {
        self.source_enum_declarations.iter()
    }

    /// The source-owned enum declaration lowered at `key`, if any.
    pub fn source_enum_declaration(&self, key: &NodeKey) -> Option<&SourceEnumDeclaration> {
        self.source_enum_declarations.get(key)
    }

    /// The source-owned enum members associated with lowered nodes.
    pub fn source_enum_members(&self) -> impl Iterator<Item = (&NodeKey, &SourceEnumMember)> {
        self.source_enum_members.iter()
    }

    /// Every lowered collection type node with the checker's type and the
    /// nodes it is made of (FR-092 "Source collection rows").
    pub fn source_collections(&self) -> impl Iterator<Item = (&NodeKey, &SourceCollection)> {
        self.collection_nodes.iter()
    }

    /// The final node key of the declared composite `declaration`, if
    /// lowering emitted one.
    pub fn composite_node(&self, declaration: &NodeKey) -> Option<&NodeKey> {
        self.composite_nodes.get(declaration)
    }

    /// The node keyed `key`.
    pub fn node(&self, key: NodeKey) -> Option<&SemanticNode> {
        self.nodes.get(&key)
    }

    /// Every node, ascending by key.
    pub fn nodes(&self) -> impl Iterator<Item = &SemanticNode> {
        self.order.iter().filter_map(|key| self.nodes.get(key))
    }

    /// Places selected by a direct clock-collection size operand.
    #[implements("FR-230-AC-67", "FSpec-FR-772-AC-4")]
    pub fn clock_size_places(&self) -> &BTreeSet<NodeKey> {
        &self.clock_size_places
    }

    /// Rank every node's key: lowering's nodes enter unranked.
    fn rank(&mut self, bounds: &Bounds, storage: &StorageBudget) -> Result<(), Stop> {
        self.order = super::key_order::sorted_by_key(
            self.nodes.keys().cloned().collect(),
            |key| key,
            bounds,
            storage,
        )?;
        Ok(())
    }

    /// Add `node` to a ranked graph, in its place in key order.
    fn insert_ranked(&mut self, node: SemanticNode) {
        if let Err(at) = self.order.binary_search(&node.key) {
            self.order.insert(at, node.key.clone());
        }
        self.nodes.insert(node.key.clone(), node);
    }

    /// Add a node finalized after the main lowering pass, provided a node
    /// with the same content-addressed identity is absent or identical.
    pub(crate) fn insert_finalized(&mut self, node: SemanticNode) -> Result<(), ()> {
        match self.nodes.get(&node.key) {
            None => {
                self.insert_ranked(node);
                Ok(())
            }
            Some(held) if held.content == node.content => Ok(()),
            Some(_) => Err(()),
        }
    }

    /// Take out a node [`Self::insert_finalized`] added.
    pub(crate) fn remove_finalized(&mut self, key: &NodeKey) {
        if self.nodes.remove(key).is_some() {
            self.order.retain(|ranked| ranked != key);
        }
    }

    /// Take out the node keyed `key`, as a re-key leaves the key it had.
    #[cfg(any(test, feature = "test-support"))]
    pub fn remove(&mut self, key: NodeKey) -> Option<SemanticNode> {
        let node = self.nodes.remove(&key)?;
        self.order.retain(|ranked| *ranked != key);
        Some(node)
    }

    /// Add an enclosing narrow node for a claims-keying fixture. The cloned
    /// checked narrow is changed to reference `operand`, so the fixture can
    /// distinguish it from the direct conversion without supplying a
    /// test-authored operation predicate.
    #[cfg(all(test, not(feature = "test-heavy")))]
    pub(crate) fn with_test_narrow_over(&self, key: NodeKey, operand: NodeKey) -> Self {
        use crate::check::test_exact::{bounds, storage};
        let mut graph = self
            .checked_copy(bounds(), storage())
            .expect("within the fixture limits");
        let mut enclosing = self
            .nodes()
            .find(|node| {
                matches!(
                    &node.content.body,
                    super::node_key::BodyTerm::Application(application)
                        if application.operation.identity() == "filament.op.numeric.narrow"
                )
            })
            .expect("the checked fixture contains a narrow node")
            .checked_copy(bounds(), storage())
            .expect("within the fixture limits");
        enclosing.key = key.clone();
        let super::node_key::BodyTerm::Application(application) = &mut enclosing.content.body
        else {
            unreachable!("the selected template is a narrow application")
        };
        application.arguments = vec![super::node_key::MemberTerm::Leaf(
            super::node_key::LeafTerm::Reference {
                target: operand.into(),
            },
        )];
        graph.insert_ranked(enclosing);
        graph
    }
}

/// One checked function, as the lowering reads it.
pub(crate) struct FunctionInput<'a> {
    /// The declared name, `::`-separated.
    pub(crate) name: &'a str,
    /// The declaration kind: a `Predicate`'s node `semantic_form` is
    /// `predicate` rather than `pure_function` (FR-092 "Function nodes"). A
    /// recursion group's members are `recursive_function` whatever their
    /// kind.
    pub(crate) kind: fsl_forms::DeclarationKind,
    /// The declaration's region.
    pub(crate) location: &'a Location,
    /// The parameters in order.
    pub(crate) parameters: &'a [(String, ValueType)],
    /// Source parameter declaration spans, separate from the body location.
    pub(crate) parameter_spans: Option<&'a [fsl_foundation::Span]>,
    /// The declared result type.
    pub(crate) result: &'a ValueType,
    /// The checked body.
    pub(crate) body: CheckedNode<'a>,
    /// The name each body slot was bound under, indexed by slot.
    pub(crate) body_slots: &'a [String],
    /// The checked measure, when one is written.
    pub(crate) measure: Option<CheckedNode<'a>>,
    /// The name each measure slot was bound under, indexed by slot.
    pub(crate) measure_slots: &'a [String],
    /// The object type `T` of each `Population<T>[N]` parameter, by
    /// parameter position (`None` for every other parameter).
    pub(crate) population_targets: &'a [Option<EffectiveId>],
    /// The object type `T` of a `Population<T>[N]` result (`None` for every
    /// other result type).
    pub(crate) result_population_target: Option<EffectiveId>,
    /// The owner and kind of a clause function synthesized from a model
    /// clause (FR-094), or `None` for a source-declared function.
    pub(crate) clause: Option<&'a ModelClause>,
}

/// One binder in scope: its slot, its parameter node and that node's
/// semantic type.
#[derive(Clone)]
struct Binder {
    slot: Slot,
    parameter: NodeRef,
    semantic_type: NodeRef,
}

/// The binders in scope at one point of a function body.
struct Binders<'s> {
    /// The name each slot was bound under.
    slot_names: &'s [String],
    /// Each binder in scope, outermost first.
    scope: Vec<Binder>,
    /// Each binder in scope by its slot. A slot is bound once at a time, so
    /// a local read finds its binder in constant time at any nesting.
    by_slot: HashMap<Slot, Binder>,
}

impl<'s> Binders<'s> {
    /// The scope that holds `parameters`.
    fn new(slot_names: &'s [String], parameters: &[Binder]) -> Self {
        let mut binders = Self {
            slot_names,
            scope: Vec::new(),
            by_slot: HashMap::new(),
        };
        for parameter in parameters {
            binders.push(parameter.clone());
        }
        binders
    }

    /// Bring `binder` into scope.
    fn push(&mut self, binder: Binder) {
        self.by_slot.insert(binder.slot, binder.clone());
        self.scope.push(binder);
    }

    /// Take the innermost binder out of scope.
    fn pop(&mut self) {
        if let Some(binder) = self.scope.pop() {
            self.by_slot.remove(&binder.slot);
        }
    }

    /// Take every binder past the first `len` out of scope.
    fn truncate(&mut self, len: usize) {
        while self.scope.len() > len {
            self.pop();
        }
    }

    /// The binder in scope for `slot`.
    fn find(&self, slot: Slot) -> Option<&Binder> {
        self.by_slot.get(&slot)
    }
}

/// Every member of a node's preimage outside every recursion group: what
/// [`node_key`] keys. [`node_key`] is a function of these members alone, so
/// equal content has one key, which [`Lowering::insert_node`] computes once.
#[derive(Clone, Eq, Hash, PartialEq)]
pub(crate) struct NodeContent {
    pub(crate) node_tag: NodeTag,
    pub(crate) semantic_form: &'static str,
    pub(crate) semantic_type: Option<NodeRef>,
    pub(crate) declaration: Option<Vec<Identifier>>,
    pub(crate) owner: Option<Owner>,
    /// FSpec FR-464's `owner_model`: set for a `protocol_clause` node alone.
    pub(crate) owner_model: Option<NodeKey>,
    pub(crate) body: BodyTerm,
}

impl DebugWith for NodeContent {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            node_tag,
            semantic_form,
            semantic_type,
            declaration,
            owner,
            owner_model,
            body,
        } = self;
        f.debug_struct("NodeContent")
            .field("node_tag", &node_tag)
            .field("semantic_form", &semantic_form)
            .field("semantic_type", &semantic_type)
            .field("declaration", &declaration)
            .field("owner", &owner)
            .field(
                "owner_model",
                &owner_model.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field("body", &With(body, table))
            .finish()
    }
}

impl std::fmt::Debug for NodeContent {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// A node whose key waits on its recursion group (FR-092 "Recursion
/// groups"): its content names a placeholder or another draft.
struct Draft {
    location: Location,
    content: NodeContent,
}

/// One exact checked body's expression-to-node correspondence. The live body
/// token keeps its allocation distinct until all pending graph keys settle.
struct CheckedBodyKeys {
    owner: filament_checked::BodyIdentity,
    length: usize,
    location: Location,
    nodes: Vec<(NodeId, Option<NodeRef>)>,
}

/// A body's immutable expression identities in one admitted graph context.
pub(crate) struct CheckedNodeKeys {
    pub(crate) owner: filament_checked::BodyIdentity,
    pub(crate) keys: Vec<Option<NodeKey>>,
}

/// A package's functions that call each other, lowered together: callees
/// outside the group come earlier in [`lowering_order`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FunctionGroup {
    /// The functions' indices, ascending.
    pub(crate) members: Vec<usize>,
    /// Whether the functions call each other (or one calls itself).
    pub(crate) recursive: bool,
}

/// What lowering yields: the graph, its model correspondence and each
/// function's node key by index.
pub(crate) struct Lowered {
    pub(crate) use_captures: use_capture::Captures,
    pub(crate) checked_node_keys: BTreeMap<filament_checked::BodyLookupKey, CheckedNodeKeys>,
    pub(crate) graph: SemanticGraph,
    /// Placeholder identities settled during this lowering pass.
    pub(crate) settled_placeholders: BTreeMap<PlaceholderId, NodeKey>,
    pub(crate) correspondence: ModelCorrespondence,
    pub(crate) functions: Vec<Option<NodeKey>>,
    /// Each binder's parameter node, by the binding node's location and
    /// the slot it binds: the roots a claim's extent is keyed by.
    pub(crate) binders: BTreeMap<BinderSite, NodeKey>,
    pub(crate) parameter_spans: BTreeMap<(NodeKey, OccurrenceOrigin), fsl_foundation::Span>,
    /// Each data parameter of each source object operation, by the object's
    /// node, the operation name and the parameter name: its type's node.
    pub(crate) source_parameter_nodes: BTreeMap<(NodeKey, String, String), NodeKey>,
    /// Each selected object or composite member and its exact value type node.
    pub(crate) source_value_member_nodes: BTreeMap<(NodeKey, String), NodeKey>,
    /// Each non-unit result type of a source object operation, by object and
    /// operation name.
    pub(crate) source_result_nodes: BTreeMap<(NodeKey, String), NodeKey>,
    /// Each `bounded_domain`/`model_population` node lowering built (FR-094,
    /// FR-380), whose `Type` occurrences take their ordinals in ascending
    /// source order.
    pub(crate) population_nodes: BTreeSet<NodeKey>,
    /// Each declared composite's node key, by its declaration key: the final
    /// key a union is sealed under (FR-319).
    pub(crate) composites: BTreeMap<NodeKey, NodeKey>,
    /// The S4 identities of each protocol's clause and emitted members,
    /// retained for FR-390's checked-body selector.
    pub(crate) protocol_members: BTreeMap<String, protocol::AdmittedProtocolMembers>,
    /// The slot expressions whose site name is built from the emitted control
    /// node: each `related` end's root location as the checker gave it, and
    /// the name its record's position in the emitted array gives it
    /// (FSpec FR-322-AC-388). `check` relocates the end under that name.
    pub(crate) related_renames: Vec<(Location, String)>,
    /// Each control's authored clause positions in its canonical related
    /// array, retaining duplicates in source order (FSpec FR-831).
    pub(crate) related_canonical_positions:
        BTreeMap<(String, filament_checked::model::protocol::ProtocolNodeId), Vec<usize>>,
    /// FSL equality facts retained by the checked equality application's key
    /// and source occurrence. Structural keys can be reused by distinct
    /// occurrences whose authored conversion decisions differ.
    pub(crate) equality_producer_data: BTreeMap<(NodeKey, Location), EqualityProducerData>,
    /// Exact identity witnesses for each equality occurrence, produced while
    /// the application and its quantity type nodes are being lowered.
    pub(crate) equality_producer_identities:
        BTreeMap<(NodeKey, Location), super::ir::EqualityProducerIdentity>,
    /// Linked dispatch decisions paired with exact lowered call occurrences.
    pub(crate) dispatch_producer_decisions: BTreeMap<(NodeKey, Location), DispatchProducerDecision>,
    pub(super) clause_populations: BTreeMap<Location, super::ClausePopulationAuthority>,
}

impl Lowered {
    pub(crate) fn resolve_node_ref(&self, reference: &NodeRef) -> Option<NodeKey> {
        match reference {
            NodeRef::Admitted(key) => Some(key.clone()),
            NodeRef::Pending(handle) => self.settled_placeholders.get(handle).cloned(),
        }
    }
}

/// Builds and keys the nodes of one package.
///
/// A node outside every recursion group is keyed when it is built. A node
/// that names a function or record still being built names it by a
/// placeholder, and is a [`Draft`] until nothing is left open; then
/// [`Self::settle`] keys the drafts in dependency order, each recursion
/// group by FR-092's group order.
pub(crate) struct Lowering<'a> {
    scope: &'a Scope,
    /// The admitted package name every structural node key is minted under.
    package_name: String,
    /// The admitted node of each distinct content: equal content is one node.
    node_index: HashMap<NodeContent, NodeKey>,
    /// The next unused ordinal of each structural path, keyed by the
    /// path's ordinal-0 identity.
    ordinals: HashMap<NodeKey, u64>,
    /// The checked unit's own source: the owner of every node it declares.
    owner: SourceOwner,
    /// Per-declaration owners for an aggregate source-unit package.
    source_owners: std::collections::BTreeMap<String, SourceOwner>,
    models: &'a [AdmittedModel],
    /// The package's units and every compound unit the check stage formed.
    units: UnitTable,
    /// Each model declaration node keyed, one-to-one with its
    /// `DeclarationKey` (FR-303).
    correspondence: ModelCorrespondence,
    /// The `protocol_profile` the unit's header selected (FR-110).
    protocol_profile: Option<&'a DefinitionReference>,
    graph: SemanticGraph,
    occurrences: &'a mut DeclarationOccurrences<Location>,
    /// Each lowered function's node, by function index.
    functions: Vec<Option<NodeRef>>,
    /// Each declared composite's node, by its declaration key.
    composites: HashMap<NodeKey, NodeRef>,
    /// The model record value type or event type each model-owned composite
    /// declaration key stands for (FR-359 item 9), built on first use.
    /// The `functions` slots and `composites` entries written since the
    /// last settle, the only keys that settle can still resolve
    /// (a settle per function group resolves its own keys, not every key
    /// the package has so far).
    unsettled_functions: Vec<usize>,
    unsettled_composites: Vec<NodeKey>,
    /// Every collection type node built, with the indices not yet settled.
    collection_facts: Vec<CollectionFact>,
    unsettled_collections: Vec<usize>,
    /// Composites whose node is being built, innermost last.
    composites_in_progress: Vec<NodeKey>,
    /// [`Self::composites_in_progress`] as a set: a chain of composites
    /// each reaching the next is as deep as it is long, so membership is
    /// a lookup, never a scan of the stack.
    composites_open: HashSet<NodeKey>,
    /// The placeholder naming each composite in progress that reached
    /// itself.
    composite_placeholders: HashMap<NodeKey, NodeRef>,
    /// Whether a recursive function group is being lowered.
    functions_open: bool,
    /// Attempt protocols stay open until their clauses include the lowered
    /// attempt nodes and pending references can settle against their keys.
    deferred_mixed_settlement: bool,
    /// The `clock_place` template node of each clock place of the unit's
    /// timed models, which a `presence_read` names (FSpec FR-322
    /// "Presence").
    timed_places: Vec<timed_clause::TimedPlace>,
    /// The key the package writer gives each clock place, by the key the
    /// checker named it with: a claim's constraints are keyed over it.
    place_final: BTreeMap<NodeKey, NodeKey>,
    /// The `clock_constraint` nodes the claims' `clock_predicate`s name.
    claim_constraints: Vec<timed_clause::ClaimConstraint>,
    /// Each placeholder, and the draft it became once built.
    placeholders: BTreeMap<PlaceholderId, Option<NodeRef>>,
    /// How many placeholders this lowering has made.
    placeholder_count: u64,
    /// The drafts, by their local handle.
    drafts: BTreeMap<PlaceholderId, Draft>,
    /// Final keys of placeholders resolved by earlier mixed settlements.
    settled_placeholders: BTreeMap<PlaceholderId, NodeKey>,
    /// The handle of each draft's content: equal content is one draft.
    draft_index: HashMap<NodeContent, PlaceholderId>,
    /// Occurrences of drafts, recorded once the drafts are keyed.
    draft_occurrences: Vec<(NodeRef, OccurrenceRole, Location, Option<usize>)>,
    /// The least model-selection site of each retained external member type
    /// node: the generated site of that node and of the nodes only it reaches
    /// when no source region, body, measure, state clause or attempt does.
    selected_model_type_sites: HashMap<NodeKey, Location>,
    /// Each binder's parameter node, by its [`BinderSite`].
    binders: BTreeMap<BinderSite, NodeKey>,
    /// Binders whose parameter node is a draft, recorded once it is keyed.
    draft_binders: Vec<(BinderSite, NodeRef)>,
    /// The declared key a field member named for a composite that was
    /// still a draft, checked against the key settle mints for it.
    peeked_declarations: BTreeMap<PlaceholderId, NodeKey>,
    /// Authored function parameters, located by the same binder site whose
    /// node is resolved when a recursion group settles.
    parameter_spans: BTreeMap<BinderSite, fsl_foundation::Span>,
    /// Each data parameter of each source object operation, by the object's
    /// node, the operation name and the parameter name: its type's node.
    source_parameter_nodes: BTreeMap<(NodeKey, String, String), NodeKey>,
    source_value_member_nodes: BTreeMap<(NodeKey, String), NodeKey>,
    retained_record_value_nodes: BTreeSet<NodeKey>,
    source_result_nodes: BTreeMap<(NodeKey, String), NodeKey>,
    /// The checking stage's bounds and construction storage.
    exec: &'a mut StageExec,
    /// The check stage's node limit (`CheckingLimits::nodes`), and the
    /// units typing left of it: each text, float or recursion leaf costs one
    /// (FR-093 "Text leaves" and FR-397 structural IEEE equality).
    node_limit: u64,
    node_budget: u64,
    /// Whether a text or float profile leaf is reachable from each composite
    /// a structural-equality leaf walk asked about.
    profile_leaf_reach: HashMap<NodeKey, bool>,
    /// FR-104: the `Origin` recording one occurrence of a named operation's
    /// `frame` node, by the operation's own identity (its declaring type
    /// and name), not by the frame node's key. Two operations whose frame
    /// content happens to coincide (equal `modifies`/`creates`/`deletes`)
    /// still key one node, but this map gives each its own occurrence, so
    /// each keeps its own `operation-contract` record (FR-104-AC-5). The
    /// first clause naming an operation, in source order, mints the
    /// occurrence; every later clause naming the same operation shares it.
    frame_origins: BTreeMap<(EffectiveId, String), OccurrenceOrigin>,
    /// Each `model_population` node built so far (FR-094, FR-380).
    population_nodes: BTreeSet<NodeKey>,
    /// The (`bound` label, population node) pairs whose one `Type`
    /// occurrence of the bound's `[N]` is recorded (FR-380).
    bound_sites: BTreeSet<(String, NodeKey)>,
    /// What lowering holds for each checked protocol declaration, by its
    /// index in the unit's protocols (FR-092).
    protocol_keys: Vec<protocol::ProtocolKey>,
    /// The name of each checked protocol declaration, by the same index.
    protocol_names: Vec<String>,
    /// Protocol keys naming placeholders in the open function/protocol SCC.
    unsettled_protocols: Vec<usize>,
    /// The member keys of each keyed protocol clause, by clause name: the
    /// nodes a refinement class catalog names (FR-375).
    protocol_members: BTreeMap<String, protocol::ProtocolMembers>,
    /// FSL equality facts retained by the checked equality application's key
    /// and source occurrence. Structural keys can be reused by distinct
    /// occurrences whose authored conversion decisions differ.
    equality_producer_data: BTreeMap<(NodeKey, Location), EqualityProducerData>,
    /// Exact identity witnesses for equality application occurrences.
    equality_producer_identities:
        BTreeMap<(NodeKey, Location), super::ir::EqualityProducerIdentity>,
    /// Linked producer decisions retained by exact call occurrence.
    dispatch_producer_decisions: BTreeMap<(NodeKey, Location), DispatchProducerDecision>,
    clause_populations: BTreeMap<Location, super::ClausePopulationAuthority>,
    dispatch_tables: &'a [DispatchTable],
    /// Attempts and compensation nodes retained for clauses delayed until
    /// their required temporal clause keys are available.
    protocol_attempts: Vec<Vec<protocol::AttemptNodes>>,
    protocol_compensations: Vec<Vec<protocol::CompensationNodes>>,
    /// Temporal clause nodes keyed before a protocol that requires them.
    temporal_keys: BTreeMap<usize, NodeRef>,
    /// Temporal clauses whose lowering refused: the refusal is reported at
    /// the clause, so a protocol requiring one is left unkeyed without a
    /// second refusal of its own.
    refused_temporals: BTreeSet<usize>,
    /// Source indices of protocols whose clause waits for a temporal clause
    /// that carries a protocol-node fairness target (QSL-4214).
    fairness_deferred_protocols: BTreeSet<usize>,
    /// Parameter nodes minted while lowering one protocol's expression
    /// bodies, by enclosing protocol declaration.
    protocol_binder_keys:
        BTreeMap<String, Vec<filament_checked::model::protocol::CheckedProtocolBinderKey>>,
    /// Exact source-parameter mapping for each protocol expression body.
    protocol_expression_binders:
        BTreeMap<String, Vec<filament_checked::model::protocol::CheckedProtocolExpressionBindings>>,
    /// See [`Lowered::related_renames`].
    related_renames: Vec<(Location, String)>,
    /// See [`Lowered::related_canonical_positions`].
    related_canonical_positions:
        BTreeMap<(String, filament_checked::model::protocol::ProtocolNodeId), Vec<usize>>,
    /// The protocol whose S4 bodies are being lowered, when any.
    active_protocol: Option<String>,
    /// Indexed only by the live body token's address, not by a semantic
    /// identity, source location or body-local node index.
    checked_body_keys: BTreeMap<filament_checked::BodyLookupKey, CheckedBodyKeys>,
    /// Only references introduced since the preceding settlement that still
    /// name a draft. Admitted expression keys need no further resolution.
    pending_checked_node_keys: Vec<(filament_checked::BodyLookupKey, usize)>,
    use_captures: use_capture::Captures,
}

/// The admitted key of `node`: a node that names no pending handle is
/// admitted when built, so a pending one here is an internal fault.
pub(crate) fn require_admitted(
    node: NodeRef,
    location: &Location,
) -> Result<NodeKey, SemanticCheckRefusal> {
    match node {
        NodeRef::Admitted(key) => Ok(key),
        NodeRef::Pending(_) => Err(fault(location, KeyFault::UnresolvedDraft)),
    }
}

/// A declared node's structural key (FSpec FR-322 "Structural node
/// identity"): the declaration's segments and, for a node with an
/// `owner_model` (a `protocol_clause` alone), one final operand naming that
/// node (FSpec FR-322 "Protocol clause owner identity").
#[implements("FR-383-AC-26", "FR-383-AC-27")]
fn declaration_key(
    package_name: &str,
    names: &[Identifier],
    owner_model: Option<&NodeKey>,
    ordinal: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<NodeKey, filament_exact::Stop> {
    let path = crate::value::node_path::owner_clause_path(
        names.iter().map(Identifier::as_str),
        owner_model,
        bounds,
    )?;
    crate::value::node_path::node_key(package_name, path, ordinal, bounds, storage)
}

/// The declared structural key of a step-relation node, which is built
/// outside a [`Lowering`]: its one declared name under the package, at
/// ordinal 0 (a unit declares one step relation per name).
pub(crate) fn admitted_step_relation_key(
    package_name: &str,
    content: &NodeContent,
    location: &Location,
    exact: super::exact_ops::Exact<'_>,
) -> Result<NodeKey, SemanticCheckRefusal> {
    let names = content
        .declaration
        .as_ref()
        .ok_or_else(|| fault(location, KeyFault::InvalidGroup))?;
    let names: Vec<String> = names.iter().map(|name| name.as_str().to_owned()).collect();
    super::declared_node_key(package_name, &names, 0, exact.bounds(), exact.storage())
        .map_err(|stop| super::stage_exec::stop_refusal(location, &stop))
}

/// The rounding mode of a carried quantity: its carrier's, `exact` for a
/// rational carrier (FSpec FR-142 "Carried quantity").
fn carrier_rounding(carried: &filament_exact::CarriedQuantityType) -> filament_exact::RoundingMode {
    match carried.carrier() {
        filament_exact::QuantityCarrier::Decimal(decimal) => decimal.rounding(),
        filament_exact::QuantityCarrier::Integer { rounding, .. } => *rounding,
        filament_exact::QuantityCarrier::Rational(_) => filament_exact::RoundingMode::Exact,
    }
}

/// The original identity of a model variant whose owner path is
/// `model/variant_type/<identity>`, `None` for any other owner path.
#[ix_trace_rs::string_edge]
#[implements("FR-531-AC-42")]
fn variant_type_identity(owner: &NodeKey) -> Option<&str> {
    use filament_exact::PathSegmentView;
    let mut path = owner.view().path();
    match (path.next(), path.next(), path.next(), path.next()) {
        (
            Some(PathSegmentView::Text("model")),
            Some(PathSegmentView::Text("variant_type")),
            Some(PathSegmentView::Text(identity)),
            None,
        ) => Some(identity),
        _ => None,
    }
}

/// `data` with each source operand fact that lowers at `Integer` (an integer
/// division, or a control node over one) retyped to the node type the operand
/// lowers at, so the emitted fact witness names the type the graph carries
/// (FR-495-AC-24).
fn data_at_lowered_types(
    scope: &Scope,
    node: CheckedNode<'_>,
    data: &EqualityProducerData,
    exact: super::exact_ops::Exact<'_>,
) -> Result<EqualityProducerData, filament_exact::Stop> {
    let mut data = data.checked_copy(exact.bounds(), exact.storage())?;
    for fact in &mut data.operand_type_facts {
        if fact.role != super::ir::EqualityUnitOperandRole::Source {
            continue;
        }
        let lowered = node
            .children()
            .into_iter()
            .nth(fact.operand_position)
            .filter(|child| child.value_type() == &fact.value_type)
            .map(|child| scope.facts.lowered_value_type(child));
        if let Some(lowered) = lowered {
            fact.value_type = lowered.checked_copy(exact.bounds(), exact.storage())?;
        }
    }
    Ok(data)
}

fn refuse(location: &Location, cause: CheckCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(cause),
    }
}

/// A broken invariant of the union lowering, never a refusal of the input.
fn union_fault(location: &Location, invariant: &'static str) -> SemanticCheckRefusal {
    fault(
        location,
        KeyFault::StageFault(filament_semantic_value::catalog::InternalFault::new(
            "S3", invariant,
        )),
    )
}

/// Observe `exec`'s cancellation, refusing with the stop at `location`.
fn poll(exec: &StageExec, location: &Location) -> Result<(), SemanticCheckRefusal> {
    exec.bounds().poll().map_err(stopped(location))
}

/// The refusal at `location` of a kernel stop.
pub(crate) fn stopped(
    location: &Location,
) -> impl Fn(filament_exact::Stop) -> SemanticCheckRefusal + '_ {
    move |stop| super::stage_exec::stop_refusal(location, &stop)
}

fn preimage_refusal(location: &Location, refusal: NodeKeyRefusal) -> SemanticCheckRefusal {
    match refusal {
        NodeKeyRefusal::InvalidGroup => fault(location, KeyFault::InvalidGroup),
        NodeKeyRefusal::Identity(identity) => refuse(location, CheckCause::Identity(identity)),
        refusal => refuse(location, CheckCause::NodePreimage(refusal)),
    }
}

/// One step of [`Lowering::type_node`]'s loop.
enum TypeStep<'v> {
    /// Build the node of this type.
    Descend(&'v ValueType),
    /// This node is built: hand its key to the frame waiting for it.
    Built(NodeRef),
}

/// A type node waiting for the node of a type inside it.
enum TypeFrame<'v> {
    /// An `option` node, waiting for its payload's node.
    Option,
    /// A collection's nodes, waiting for its element's node.
    Collection(&'v CollectionType),
    /// A map's nodes: its built key node, waiting for its value's node.
    Map(&'v MapType, NodeRef),
    /// A map whose key type is being built, before its values' type.
    MapKey(&'v MapType),
    /// A declared record or tuple, waiting for its next member's node.
    Composite(CompositeFrame<'v>),
}

/// A declared record or tuple whose node is being built.
struct CompositeFrame<'v> {
    declaration: NodeKey,
    /// The declaration's qualified name.
    name: Vec<Identifier>,
    /// Where its `declaration` occurrence is located.
    site: Location,
    shape: &'v CompositeShape,
    /// The members built so far, in declaration order.
    members: Vec<MemberTerm>,
    /// The record field whose type node is being built.
    awaiting: Option<&'v FieldDeclaration>,
    /// The payload type nodes built so far of the union member being built,
    /// in position order.
    payload: Vec<NodeRef>,
}

impl CompositeFrame<'_> {
    /// Append the member whose type node is `key`: a record field's
    /// binding (an optional one's through `optional`), a tuple position's
    /// reference, or the next payload type of the union member being built.
    fn accept(&mut self, key: NodeRef) {
        if matches!(self.shape, CompositeShape::Union(_)) {
            self.payload.push(key);
            return;
        }
        let reference = LeafTerm::reference_node(key);
        self.members.push(match self.awaiting.take() {
            None => MemberTerm::Leaf(reference),
            Some(field) => MemberTerm::binding(
                field.name(),
                match field.presence() {
                    Presence::Required => BindingValue::Leaf(reference),
                    Presence::Optional => BindingValue::named_leaf("optional", reference),
                },
            ),
        });
    }
}

/// How a declared composite's node starts.
enum OpenComposite<'v> {
    /// Its node, or the placeholder naming it while it is being built.
    Built(NodeRef),
    /// Its frame: its members are still to build.
    Open(CompositeFrame<'v>),
}

/// One step of [`Lowering::expression`]'s loop.
enum LowerStep<'n> {
    /// Lower this checked node.
    Descend(CheckedNode<'n>),
    /// A node is lowered to this term: hand it to the frame waiting for it.
    Lowered(CapturedLeaf),
}

/// A checked node waiting for the terms of its operands.
enum LowerFrame<'n> {
    /// Retain the exact term returned for this checked occurrence.
    Retain(CheckedNode<'n>),
    /// An application or value node over its operands, in order.
    Operands(Box<OperandsFrame<'n>>),
    /// `let`: its value, then its body under the new binder.
    Let(Box<LetFrame<'n>>),
    /// A one-binder operation: its source, then its body under the binder.
    Binder(Box<BinderFrame<'n>>),
    /// `seq(i in low .. high: body)`: its bounds, then its body over the
    /// integer-range source under the sequence binder.
    Seq(Box<SeqFrame<'n>>),
    /// `deref(r).f` over the reference `r`, of object type `object`.
    Attribute {
        node: CheckedNode<'n>,
        object: NodeKey,
        name: &'n str,
        explicit_deref: bool,
    },
    /// A record value: its present fields' values, in declaration order.
    Record(Box<RecordFrame<'n>>),
    /// `fold`/`reduce`: its source, its identity, then its step under the
    /// accumulator and element binders.
    Fold(Box<FoldFrame<'n>>),
    /// `case`: its scrutinee, then each arm's body under the arm's binders.
    Case(Box<CaseFrame<'n>>),
    /// A clock collection's slot-presence quantifier, after lowering its owner.
    SlotPresence {
        node: CheckedNode<'n>,
        field: String,
        all: bool,
    },
    /// A clock collection read as a value (`size(r.q)`): its slot domain,
    /// after lowering its owner.
    SlotDomain {
        node: CheckedNode<'n>,
        field: String,
    },
}

/// A checked node's operands, in order.
#[derive(Clone, Copy)]
enum Operands<'n> {
    One(&'n NodeId),
    Two(&'n NodeId, &'n NodeId),
    Three(&'n NodeId, &'n NodeId, &'n NodeId),
    Each(&'n [NodeId]),
    /// A map's source-ordered key/value operands, flattened key then value.
    Map(&'n [(NodeId, NodeId)]),
    FirstThenEach(&'n NodeId, &'n [NodeId]),
    /// A dispatch call's receiver, then its arguments.
    Receiver(&'n NodeId, &'n [NodeId]),
}

impl<'n> Operands<'n> {
    fn len(self) -> usize {
        match self {
            Self::One(_) => 1,
            Self::Two(..) => 2,
            Self::Three(..) => 3,
            Self::Each(nodes) => nodes.len(),
            Self::Map(entries) => entries.len().saturating_mul(2),
            Self::FirstThenEach(_, nodes) => nodes.len() + 1,
            Self::Receiver(_, arguments) => arguments.len() + 1,
        }
    }

    fn get(self, index: usize) -> Option<NodeId> {
        let operand = match (self, index) {
            (Self::One(first) | Self::Two(first, _) | Self::Three(first, _, _), 0)
            | (Self::Receiver(first, _), 0) => Some(first),
            (Self::FirstThenEach(first, _), 0) => Some(first),
            (Self::Two(_, second) | Self::Three(_, second, _), 1) => Some(second),
            (Self::Three(_, _, third), 2) => Some(third),
            (Self::Each(nodes), index) => nodes.get(index),
            (Self::Map(entries), index) => {
                entries
                    .get(index / 2)
                    .map(|(key, value)| if index % 2 == 0 { key } else { value })
            }
            (Self::FirstThenEach(_, nodes), index) => nodes.get(index.checked_sub(1)?),
            (Self::Receiver(_, arguments), index) => arguments.get(index.checked_sub(1)?),
            (Self::One(_) | Self::Two(..) | Self::Three(..), _) => None,
        };
        operand.copied()
    }
}

/// What an operands frame keys once its operands are lowered.
enum Keyed {
    /// An application node.
    Application(Operator, Operation),
    /// A `value` node of this form, typed at this type node, whose body
    /// aggregates the operands.
    Value(&'static str, NodeRef),
    /// A map value, whose source-ordered key/value pairs are grouped in its body.
    MapValue(NodeRef),
    /// A union construction (FSpec FR-440 "Union value node"): the
    /// `union_value` node typed at the union's type node, whose body is one
    /// binding of the active member's name over the payload terms.
    UnionValue {
        semantic_type: NodeRef,
        member: String,
    },
    /// A present option's payload binding, typed at its option node.
    OptionValue(NodeRef),
}

/// A node over its operands' terms.
struct OperandsFrame<'n> {
    node: CheckedNode<'n>,
    operands: Operands<'n>,
    /// The next operand to lower.
    next: usize,
    /// The terms so far: a call's callee reference, then each operand's.
    terms: Vec<CapturedLeaf>,
    keyed: Keyed,
}

/// `let name = value in body`.
struct LetFrame<'n> {
    node: CheckedNode<'n>,
    slot: Slot,
    value: CheckedNode<'n>,
    body: CheckedNode<'n>,
    /// The value's term and the binder's name, once the value is lowered.
    bound: Option<(CapturedLeaf, String, NodeRef)>,
}

/// A one-binder operation's operands `[ref(source), binding{name,
/// ref(body)}]`, the binder typed at `source`'s element type.
struct BinderFrame<'n> {
    node: CheckedNode<'n>,
    slot: Slot,
    source: CheckedNode<'n>,
    body: CheckedNode<'n>,
    operator: Operator,
    operation: Operation,
    /// The source's term and the binder's name, once the source is lowered.
    bound: Option<(CapturedLeaf, String)>,
}

/// `seq(i in low .. high: body)`'s bounds and body under its integer binder.
struct SeqFrame<'n> {
    node: CheckedNode<'n>,
    slot: Slot,
    high: CheckedNode<'n>,
    body: CheckedNode<'n>,
    low_term: Option<CapturedLeaf>,
    high_term: Option<CapturedLeaf>,
    bound: Option<String>,
}

/// A record value's members, one binding per declared field.
struct RecordFrame<'n> {
    node: CheckedNode<'n>,
    semantic_type: NodeRef,
    fields: Vec<FieldDeclaration>,
    slots: &'n [RecordSlot<NodeId>],
    members: Vec<CapturedMember>,
}

/// `case` over a union: the arms are lowered in the union's declared member
/// order, which is the order the checked node holds them in.
struct CaseFrame<'n> {
    node: CheckedNode<'n>,
    /// The scrutinee's union declaration.
    declaration: NodeKey,
    arms: &'n [CaseArm<NodeId>],
    /// The scrutinee's term, once it is lowered.
    scrutinee: Option<CapturedLeaf>,
    /// The arms lowered so far: each a binding of the member's name over its
    /// binder aggregate and its body.
    lowered: Vec<CapturedMember>,
    /// The arm whose body is being lowered.
    open: Option<OpenArm>,
}

/// An arm whose binders are in scope and whose body is being lowered.
struct OpenArm {
    /// The parameter node of each binder, in payload position order.
    parameters: Vec<NodeRef>,
}

/// `fold`/`reduce` over `source`.
struct FoldFrame<'n> {
    node: CheckedNode<'n>,
    accumulator: Slot,
    binder: Slot,
    source: CheckedNode<'n>,
    step: CheckedNode<'n>,
    identity: Option<CheckedNode<'n>>,
    stage: FoldStage,
}

#[allow(
    clippy::large_enum_variant,
    reason = "this stage lives inside the already boxed FoldFrame; boxing its LeafTerm payload would add a second allocation per fold"
)]
enum FoldStage {
    /// The source is being lowered.
    Source,
    /// The identity is being lowered.
    Identity(CapturedLeaf),
    /// The step is being lowered under the accumulator and element binders.
    Step {
        source: CapturedLeaf,
        identity: Option<CapturedLeaf>,
        accumulator: String,
        binder: String,
    },
}

/// `name`'s `::`-separated segments, each an identifier.
fn qualified_name(
    name: &str,
    location: &Location,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Vec<Identifier>, SemanticCheckRefusal> {
    identifiers(name.split("::"), location, exact)
}

/// `segments` as a qualified name's identifiers, refusing the first segment
/// that is not one.
fn identifiers<'s>(
    segments: impl IntoIterator<Item = &'s str>,
    location: &Location,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Vec<Identifier>, SemanticCheckRefusal> {
    segments
        .into_iter()
        .map(|segment| identifier(segment, location, exact))
        .collect()
}

/// `name` as a binding name admitted under `exact`'s bounds, refusing a name
/// that is not an identifier.
fn binding_name(
    name: &str,
    location: &Location,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Identifier, SemanticCheckRefusal> {
    if !filament_exact::is_identifier(name, exact.bounds(), exact.storage())
        .map_err(stopped(location))?
    {
        return Err(refuse(
            location,
            CheckCause::NodePreimage(NodeKeyRefusal::EmptyBindingName),
        ));
    }
    Identifier::construct(name.to_owned(), exact.bounds(), exact.storage())
        .map_err(stopped(location))
}

/// `segment` as an identifier admitted under `exact`'s bounds, refusing a
/// segment that is not one.
fn identifier(
    segment: &str,
    location: &Location,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Identifier, SemanticCheckRefusal> {
    if !filament_exact::is_identifier(segment, exact.bounds(), exact.storage())
        .map_err(stopped(location))?
    {
        return Err(refuse(
            location,
            CheckCause::NodePreimage(NodeKeyRefusal::InvalidQualifiedNameSegment {
                segment: segment.to_owned(),
            }),
        ));
    }
    Identifier::construct(segment.to_owned(), exact.bounds(), exact.storage())
        .map_err(stopped(location))
}

fn collection_form(kind: CollectionKind) -> &'static str {
    match kind {
        CollectionKind::Sequence => "sequence",
        CollectionKind::Set => "set",
        CollectionKind::Bag => "bag",
        CollectionKind::OrderedSet => "ordered_set",
    }
}

fn arithmetic_suffix(operator: ArithmeticOperator) -> &'static str {
    match operator {
        ArithmeticOperator::Add => "add",
        ArithmeticOperator::Subtract => "sub",
        ArithmeticOperator::Multiply => "mul",
        ArithmeticOperator::Divide => "div",
    }
}

fn ordering_suffix(operator: OrderingOperator) -> &'static str {
    match operator {
        OrderingOperator::Less => "lt",
        OrderingOperator::LessOrEqual => "le",
        OrderingOperator::Greater => "gt",
        OrderingOperator::GreaterOrEqual => "ge",
    }
}

/// Which leaves an operation's catalog entry names (FR-093 "Application
/// nodes" and FR-397 structural IEEE equality).
#[derive(Clone, Copy)]
enum LeafSource<'t> {
    /// Every text or float profile leaf of this compared type (`operand:0`, `inner:0`).
    Compared(&'t ValueType),
    /// Every text leaf of the element type of this `set`, `bag` or
    /// `ordered_set` result (`result_inner`).
    ResultInner(&'t ValueType),
}

/// One profile leaf the structural operation walk appends at its path.
#[derive(Clone, Copy)]
enum Leaf {
    /// A text leaf of this profile.
    Text(TextProfile),
    /// An IEEE float leaf.
    Float,
    /// A recursion leaf into the composite entered after this many segments.
    Recursion(usize),
}

/// One path segment as the walk holds it: a field name borrowed from its
/// declaration, so the walk allocates no name per step.
#[derive(Clone, Copy)]
enum WalkSegment<'w> {
    /// `field:<name>`, the name already checked to be an identifier.
    Field(&'w str),
    /// `position:<n>`.
    Position(u64),
    /// `inner`.
    Inner,
    /// `member:<name>`, the name already checked to be an identifier.
    Member(&'w str),
}

impl WalkSegment<'_> {
    /// The key segment itself.
    fn materialize(
        self,
        location: &Location,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<LeafSegment, SemanticCheckRefusal> {
        Ok(match self {
            Self::Field(name) => LeafSegment::Field(identifier(name, location, exact)?),
            Self::Position(position) => LeafSegment::Position(position),
            Self::Inner => LeafSegment::Inner,
            Self::Member(name) => LeafSegment::Member(identifier(name, location, exact)?),
        })
    }
}

/// One interned path prefix: its last segment and its parent prefix.
/// Leaves that share a prefix share its nodes, so the walk holds each prefix
/// once however many leaves end under it.
struct PathNode<'w> {
    parent: Option<usize>,
    segment: WalkSegment<'w>,
}

/// One segment of the walk's current path, and its interned node once a
/// leaf under it has been appended.
struct StackEntry<'w> {
    segment: WalkSegment<'w>,
    interned: Option<usize>,
}

/// One structural profile-leaf walk (FR-093 text leaves; FR-397 IEEE leaves).
///
/// The walk runs on the walker toolkit ([`filament_walk::walk`]), one typed
/// frame per entered type (FR-258), so its native stack use is the same at
/// every depth. Its heap stack holds, for each type on the current path,
/// that type's frame and its not yet entered siblings: every one an element
/// of a declared type the check stage already charged (FR-062's declaration
/// preimage bytes for a parameter's type, and one work unit for each
/// composite the walk enters).
struct LeafWalk<'w> {
    /// The package's declared composites.
    types: &'w TypeEnvironment,
    /// Where the walked type is compared: every refusal names it.
    location: &'w Location,
    /// The checking work count: each composite the walk enters charges one
    /// unit, and each leaf charges its materialized key bytes.
    exec: &'w mut StageExec,
    /// Whether a text or float profile leaf is reachable from each composite asked so far.
    reach: &'w mut HashMap<NodeKey, bool>,
    /// The path from the compared type.
    stack: Vec<StackEntry<'w>>,
    /// Every path prefix a leaf was appended under, shared between leaves.
    prefixes: Vec<PathNode<'w>>,
    /// The leaves appended so far, each at its interned path (`None` for
    /// the empty path).
    leaves: Vec<(Option<usize>, Leaf)>,
    /// The open composites, in the order the walk entered them.
    open: Vec<NodeKey>,
    /// The path length each open composite was entered at.
    entered_at: HashMap<NodeKey, usize>,
    /// The node-limit units left.
    budget: u64,
    /// The node limit, which a refusal names.
    limit: u64,
}

/// One type the structural profile-leaf walk reaches.
#[derive(Clone, Copy)]
enum LeafVisit<'w> {
    /// `value_type`, reached one `segment` below the path (none for the
    /// compared type itself).
    Type {
        segment: Option<WalkSegment<'w>>,
        value_type: &'w ValueType,
    },
    /// A record field (rule 5): `field:<name>`, then the field's type, an
    /// optional field's through `inner`.
    Field(&'w FieldDeclaration),
    /// A union member (FSpec FR-440 "Structural leaves"): `member:<name>`,
    /// then each payload type at `position:<i>`, `i` its index in the
    /// member's payload even when the payload is one type.
    Member(&'w UnionMemberDeclaration),
}

/// One entered type: what leaving it undoes.
struct LeafFrame {
    /// Whether entering it pushed a path segment.
    segment: bool,
    /// The open-list length on entry, when it opened a composite.
    opened: Option<usize>,
}

impl<'w> filament_walk::Walk for LeafWalk<'w> {
    type Node = LeafVisit<'w>;
    type Frame = LeafFrame;
    type Stop = SemanticCheckRefusal;

    fn enter(
        &mut self,
        visit: LeafVisit<'w>,
        children: &mut filament_walk::Children<'_, LeafVisit<'w>>,
    ) -> ControlFlow<SemanticCheckRefusal, LeafFrame> {
        let mut queued = Vec::new();
        let frame = match visit {
            LeafVisit::Type {
                segment,
                value_type,
            } => {
                if let Some(segment) = segment {
                    self.push(segment);
                }
                let opened = self.enter_type(value_type, &mut queued);
                LeafFrame {
                    segment: segment.is_some(),
                    opened: into_flow(opened)?,
                }
            }
            LeafVisit::Member(member) => {
                let name = member.identifier();
                let admitted =
                    filament_exact::is_identifier(name, self.exec.bounds(), self.exec.storage())
                        .map_err(stopped(self.location));
                if !into_flow(admitted)? {
                    return ControlFlow::Break(refuse(
                        self.location,
                        CheckCause::NodePreimage(NodeKeyRefusal::EmptyBindingName),
                    ));
                }
                self.push(WalkSegment::Member(name));
                queued.extend(
                    (0_u64..)
                        .zip(member.positions())
                        .map(|(position, value_type)| LeafVisit::Type {
                            segment: Some(WalkSegment::Position(position)),
                            value_type,
                        }),
                );
                LeafFrame {
                    segment: true,
                    opened: None,
                }
            }
            LeafVisit::Field(field) => {
                let name = field.name();
                let admitted =
                    filament_exact::is_identifier(name, self.exec.bounds(), self.exec.storage())
                        .map_err(stopped(self.location));
                if !into_flow(admitted)? {
                    return ControlFlow::Break(refuse(
                        self.location,
                        CheckCause::NodePreimage(NodeKeyRefusal::EmptyBindingName),
                    ));
                }
                self.push(WalkSegment::Field(name));
                queued.push(LeafVisit::Type {
                    segment: (field.presence() == Presence::Optional).then_some(WalkSegment::Inner),
                    value_type: field.value_type(),
                });
                LeafFrame {
                    segment: true,
                    opened: None,
                }
            }
        };
        children.extend(queued);
        ControlFlow::Continue(frame)
    }

    fn exit(&mut self, frame: LeafFrame) -> ControlFlow<SemanticCheckRefusal> {
        if let Some(open) = frame.opened {
            for closed in self.open.drain(open..) {
                self.entered_at.remove(&closed);
            }
        }
        if frame.segment {
            self.stack.pop();
        }
        ControlFlow::Continue(())
    }
}

/// `result` as the walk's control flow.
fn into_flow<T>(result: Result<T, SemanticCheckRefusal>) -> ControlFlow<SemanticCheckRefusal, T> {
    match result {
        Ok(value) => ControlFlow::Continue(value),
        Err(refusal) => ControlFlow::Break(refusal),
    }
}

impl<'w> LeafWalk<'w> {
    /// Walk `value_type`, appending each text, float and recursion leaf in the
    /// order the walk reaches it.
    fn run(&mut self, value_type: &'w ValueType) -> Result<(), SemanticCheckRefusal> {
        let root = LeafVisit::Type {
            segment: None,
            value_type,
        };
        match filament_walk::walk(self, root) {
            ControlFlow::Continue(()) => Ok(()),
            ControlFlow::Break(refusal) => Err(refusal),
        }
    }

    /// Extend the path by `segment`.
    fn push(&mut self, segment: WalkSegment<'w>) {
        self.stack.push(StackEntry {
            segment,
            interned: None,
        });
    }

    /// Enter `value_type` at the walk's path: append its leaf, or queue the
    /// types inside it. Returns the open-list length on entry when it opens
    /// a composite.
    fn enter_type(
        &mut self,
        value_type: &'w ValueType,
        queued: &mut Vec<LeafVisit<'w>>,
    ) -> Result<Option<usize>, SemanticCheckRefusal> {
        let location = self.location;
        match value_type {
            // Rule 1.
            ValueType::Text(text) => self.append(Leaf::Text(text.profile()), location)?,
            ValueType::Float(_) => self.append(Leaf::Float, location)?,
            // Native String is not profile-bounded Text and adds no Text leaf.
            ValueType::String => {}
            ValueType::Bytes | ValueType::JsonObject => {}
            // Rule 2.
            ValueType::Option(payload) => queued.push(LeafVisit::Type {
                segment: Some(WalkSegment::Inner),
                value_type: payload,
            }),
            ValueType::Collection(collection) => queued.push(LeafVisit::Type {
                segment: Some(WalkSegment::Inner),
                value_type: collection.element(),
            }),
            ValueType::Map(map) => queued.push(LeafVisit::Type {
                segment: Some(WalkSegment::Inner),
                value_type: map.values(),
            }),
            // An opaque step identity holds no selectable text or float leaf.
            ValueType::Composite(declaration)
                if crate::check::step_read::identity_of_key(declaration).is_some() => {}
            ValueType::Composite(declaration) => {
                // A composite from which no profile leaf is reachable adds no
                // leaf, open or not, so the walk does not enter it (rules 3
                // and 4).
                if !self.reaches_profile_leaf(declaration.clone(), location)? {
                    return Ok(None);
                }
                // Rule 3: an open composite ends the path.
                if let Some(entered) = self.entered(declaration.clone()) {
                    self.append(Leaf::Recursion(entered), location)?;
                    return Ok(None);
                }
                // Rules 4 and 5.
                let types = self.types;
                let Some(composite) = types
                    .composite(declaration, self.exec.bounds(), self.exec.storage())
                    .map_err(stopped(location))?
                else {
                    return Err(fault(
                        location,
                        KeyFault::UnknownComposite(declaration.clone()),
                    ));
                };
                poll(self.exec, location)?;
                let open = self.open.len();
                self.open.push(declaration.clone());
                self.entered_at
                    .insert(declaration.clone(), self.stack.len());
                match composite.shape() {
                    CompositeShape::Record(fields) => {
                        queued.extend(fields.iter().map(LeafVisit::Field));
                    }
                    CompositeShape::Tuple(positions) => {
                        queued.extend((0_u64..).zip(positions).map(|(position, value_type)| {
                            LeafVisit::Type {
                                segment: Some(WalkSegment::Position(position)),
                                value_type,
                            }
                        }));
                    }
                    CompositeShape::Union(members) => {
                        queued.extend(members.iter().map(LeafVisit::Member));
                    }
                }
                return Ok(Some(open));
            }
            // Rule 6.
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Enum(_)
            | ValueType::Reference(_)
            | ValueType::ClockReference
            | ValueType::Population(_) => {}
            ValueType::Uuid | ValueType::Timestamp => {}
        }
        Ok(None)
    }

    /// Whether a text or float profile leaf is reachable from `declaration`
    /// (FR-093 "Text leaves"; FR-397 structural IEEE equality). One search
    /// answers it for every composite
    /// reachable from `declaration` whose answer is not yet known, and keeps
    /// each answer for the lowering's later walks, so a chain of composites
    /// is searched once, not once per link.
    fn reaches_profile_leaf(
        &mut self,
        declaration: NodeKey,
        location: &Location,
    ) -> Result<bool, SemanticCheckRefusal> {
        if crate::check::step_read::identity_of_key(&declaration).is_some() {
            return Ok(false);
        }
        if let Some(reaches) = self.reach.get(&declaration) {
            return Ok(*reaches);
        }
        let types = self.types;
        // Each composite reached and not yet answered, with the unanswered
        // composites its members name; and those whose members name a profile
        // leaf, or a composite known to reach one.
        let mut names: HashMap<NodeKey, Vec<NodeKey>> = HashMap::new();
        let mut reaching: Vec<NodeKey> = Vec::new();
        let mut pending = vec![declaration.clone()];
        while let Some(composite) = pending.pop() {
            if names.contains_key(&composite) {
                continue;
            }
            let mut members: Vec<&ValueType> = match types
                .composite(&composite, self.exec.bounds(), self.exec.storage())
                .map_err(stopped(location))?
                .map(|c| c.shape())
            {
                Some(CompositeShape::Record(fields)) => {
                    fields.iter().map(FieldDeclaration::value_type).collect()
                }
                Some(CompositeShape::Tuple(positions)) => positions.iter().collect(),
                Some(CompositeShape::Union(union_members)) => union_members
                    .iter()
                    .flat_map(|member| member.positions())
                    .collect(),
                None => return Err(fault(location, KeyFault::UnknownComposite(composite))),
            };
            let mut named = Vec::new();
            let mut direct = false;
            while let Some(value_type) = members.pop() {
                match value_type {
                    ValueType::Text(_) | ValueType::Float(_) => direct = true,
                    ValueType::Option(payload) => members.push(payload),
                    ValueType::Collection(collection) => members.push(collection.element()),
                    ValueType::Map(map) => members.push(map.values()),
                    ValueType::Composite(next) => match self.reach.get(next) {
                        Some(true) => direct = true,
                        Some(false) => {}
                        None => {
                            named.push(next.clone());
                            pending.push(next.clone());
                        }
                    },
                    ValueType::Boolean
                    | ValueType::Integer
                    | ValueType::Int(_)
                    | ValueType::Rational(_)
                    | ValueType::Decimal(_)
                    | ValueType::Quantity(_)
                    | ValueType::BoundedQuantity(_)
                    | ValueType::CarriedQuantity(_)
                    | ValueType::String
                    | ValueType::Enum(_)
                    | ValueType::Reference(_)
                    | ValueType::ClockReference
                    | ValueType::Population(_) => {}
                    ValueType::Uuid | ValueType::Timestamp => {}
                    ValueType::Bytes | ValueType::JsonObject => {}
                }
            }
            if direct {
                reaching.push(composite.clone());
            }
            names.insert(composite, named);
        }
        // A composite reaches a profile leaf when one it names does: follow
        // the names backwards from every composite that reaches one directly.
        let mut named_by: HashMap<NodeKey, Vec<NodeKey>> = HashMap::new();
        for (composite, named) in &names {
            for next in named {
                named_by
                    .entry(next.clone())
                    .or_default()
                    .push(composite.clone());
            }
        }
        let mut reaches = HashSet::new();
        while let Some(composite) = reaching.pop() {
            if reaches.insert(composite.clone()) {
                reaching.extend(named_by.get(&composite).into_iter().flatten().cloned());
            }
        }
        for composite in names.keys() {
            self.reach
                .insert(composite.clone(), reaches.contains(composite));
        }
        Ok(reaches.contains(&declaration))
    }

    /// The path length `declaration` was entered at, when it is open.
    fn entered(&self, declaration: NodeKey) -> Option<usize> {
        self.entered_at.get(&declaration).copied()
    }

    /// Intern the current path, sharing every prefix an earlier leaf
    /// interned, and return its last node (`None` for the empty path).
    fn intern(&mut self) -> Option<usize> {
        let mut parent = None;
        for entry in &mut self.stack {
            let node = match entry.interned {
                Some(node) => node,
                None => {
                    self.prefixes.push(PathNode {
                        parent,
                        segment: entry.segment,
                    });
                    let node = self.prefixes.len() - 1;
                    entry.interned = Some(node);
                    node
                }
            };
            parent = Some(node);
        }
        parent
    }

    /// Append `leaf` at the current path, charging one unit of the node
    /// limit.
    fn append(&mut self, leaf: Leaf, location: &Location) -> Result<(), SemanticCheckRefusal> {
        self.budget = self.budget.checked_sub(1).ok_or_else(|| {
            refuse(
                location,
                CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                    stage: CheckingStage::Typing,
                    kind: CheckingLimitKind::Nodes,
                    limit: self.limit,
                    // `budget` reaches 0 once exactly `self.limit` leaves
                    // have been appended; this one would have been the
                    // `self.limit + 1`-th.
                    actual: u128::from(self.limit) + 1,
                    region: None,
                })),
            )
        })?;
        poll(self.exec, location)?;
        let path = self.intern();
        self.leaves.push((path, leaf));
        Ok(())
    }

    /// The segments of the interned path ending at `node`, root first.
    fn path(
        &self,
        node: Option<usize>,
        location: &Location,
    ) -> Result<Vec<LeafSegment>, SemanticCheckRefusal> {
        let exact = super::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage());
        let mut segments = Vec::new();
        let mut at = node;
        while let Some(index) = at {
            let prefix = &self.prefixes[index];
            segments.push(prefix.segment.materialize(location, exact)?);
            at = prefix.parent;
        }
        segments.reverse();
        Ok(segments)
    }
}

impl<'a> Lowering<'a> {
    /// The execution context this lowering builds and retains values under.
    pub(crate) fn exec(&self) -> &StageExec {
        self.exec
    }

    /// The catalogued all-instances operation over a population. Both the
    /// refinement population read and `allInstances` use this same operation
    /// and member construction.
    fn all_instances_operation(
        &mut self,
        result_type: &ValueType,
        location: &Location,
    ) -> Result<Operation, SemanticCheckRefusal> {
        let object = self.referenced_object(result_type, location)?;
        Ok(Operation {
            member: Some(Member::TypeArgument {
                declaration: object,
                alias: None,
            }),
            ..Operation::plain("filament.op.model.all_instances")
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new_with_source_owners(
        scope: &'a Scope,
        owner: &SourceOwner,
        source_owners: &std::collections::BTreeMap<String, SourceOwner>,
        models: &'a [AdmittedModel],
        dispatch_tables: &'a [DispatchTable],
        units: UnitTable,
        protocol_profile: Option<&'a DefinitionReference>,
        function_count: usize,
        occurrences: &'a mut DeclarationOccurrences<Location>,
        exec: &'a mut StageExec,
        package_name: &str,
    ) -> Self {
        Self {
            package_name: package_name.to_owned(),
            node_index: HashMap::new(),
            ordinals: HashMap::new(),
            scope,
            owner: owner.clone(),
            source_owners: source_owners.clone(),
            models,
            dispatch_tables,
            units,
            correspondence: filament_checked::construct::model_correspondence(),
            protocol_profile,
            graph: SemanticGraph::default(),
            occurrences,
            functions: vec![None; function_count],
            composites: HashMap::new(),
            unsettled_functions: Vec::new(),
            unsettled_composites: Vec::new(),
            collection_facts: Vec::new(),
            unsettled_collections: Vec::new(),
            composites_in_progress: Vec::new(),
            composites_open: HashSet::new(),
            composite_placeholders: HashMap::new(),
            functions_open: false,
            deferred_mixed_settlement: false,
            timed_places: Vec::new(),
            place_final: BTreeMap::new(),
            claim_constraints: Vec::new(),
            placeholders: BTreeMap::new(),
            placeholder_count: 0,
            drafts: BTreeMap::new(),
            settled_placeholders: BTreeMap::new(),
            draft_index: HashMap::new(),
            draft_occurrences: Vec::new(),
            selected_model_type_sites: HashMap::new(),
            binders: BTreeMap::new(),
            draft_binders: Vec::new(),
            peeked_declarations: BTreeMap::new(),
            parameter_spans: BTreeMap::new(),
            source_parameter_nodes: BTreeMap::new(),
            source_value_member_nodes: BTreeMap::new(),
            retained_record_value_nodes: BTreeSet::new(),
            source_result_nodes: BTreeMap::new(),
            exec,
            node_limit: u64::MAX,
            node_budget: u64::MAX,
            profile_leaf_reach: HashMap::new(),
            frame_origins: BTreeMap::new(),
            population_nodes: BTreeSet::new(),
            bound_sites: BTreeSet::new(),
            protocol_keys: Vec::new(),
            protocol_names: Vec::new(),
            protocol_members: BTreeMap::new(),
            equality_producer_data: BTreeMap::new(),
            equality_producer_identities: BTreeMap::new(),
            dispatch_producer_decisions: BTreeMap::new(),
            clause_populations: BTreeMap::new(),
            protocol_attempts: Vec::new(),
            protocol_compensations: Vec::new(),
            temporal_keys: BTreeMap::new(),
            refused_temporals: BTreeSet::new(),
            fairness_deferred_protocols: BTreeSet::new(),
            protocol_binder_keys: BTreeMap::new(),
            protocol_expression_binders: BTreeMap::new(),
            related_renames: Vec::new(),
            related_canonical_positions: BTreeMap::new(),
            active_protocol: None,
            checked_body_keys: BTreeMap::new(),
            pending_checked_node_keys: Vec::new(),
            unsettled_protocols: Vec::new(),
            use_captures: use_capture::Captures::default(),
        }
    }

    /// Bound the profile-leaf walks by the node limit `limit`, of which typing
    /// used `used`.
    pub(crate) fn with_node_limit(mut self, limit: u64, used: u64) -> Self {
        self.node_limit = limit;
        self.node_budget = limit.saturating_sub(used);
        self
    }

    /// Observe the stage's cancellation before one more step, refusing with
    /// the stop at `location`.
    fn poll(&self, location: &Location) -> Result<(), SemanticCheckRefusal> {
        poll(self.exec, location)
    }

    /// The stage's bounded exact arithmetic.
    pub(crate) fn exact(&self) -> super::exact_ops::Exact<'_> {
        super::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage())
    }

    /// The finished graph, its model correspondence and each
    /// function's key. Every node that no region denotes gets its one
    /// `generated` occurrence (FR-093), at `root`.
    #[implements("FR-531-AC-65")]
    pub(crate) fn finish(mut self, root: &Location) -> Result<Lowered, SemanticCheckRefusal> {
        let checked_node_keys = self.finish_checked_node_keys()?;
        for record in &self.use_captures.records {
            if record.node.admitted().is_none() || record.origin.is_none() {
                return Err(fault(root, KeyFault::UnresolvedDraft));
            }
        }
        self.graph
            .rank(self.exec.bounds(), self.exec.storage())
            .map_err(|stop| super::stage_exec::stop_refusal(root, &stop))?;
        let enclosing = enclosing_declarations(
            &self.graph,
            self.occurrences,
            &self.selected_model_type_sites,
        );
        let exact = super::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage());
        for key in self.graph.nodes.keys() {
            if !self.occurrences.has(key.clone()) {
                let at = enclosing.get(key).unwrap_or(root);
                self.occurrences
                    .record(key.clone(), OccurrenceRole::Generated, at.clone(), exact)
                    .map_err(|stop| super::stage_exec::stop_refusal(at, &stop))?;
            }
        }
        // By node first: an occurrence of another node costs one hash.
        let mut parameter_sites: HashMap<NodeKey, BTreeMap<Location, _>> = HashMap::new();
        for (site, span) in &self.parameter_spans {
            if let Some(key) = self.binders.get(site) {
                let sites = parameter_sites.entry(key.clone()).or_default();
                sites.insert(site.binder.clone(), *span);
            }
        }
        // Only each node's own occurrences' order decides which one a site's
        // span goes to, so the nodes may come in any order.
        let parameter_spans: BTreeMap<_, _> = self
            .occurrences
            .iter_any_order()
            .filter_map(|(key, origin, location)| {
                // The declaration occurrence precedes reads of its parameter;
                // removing the site assigns its span to that one occurrence only.
                let span = parameter_sites.get_mut(&key)?.remove(location)?;
                Some(((key, origin), span))
            })
            .collect();
        if let Some(query) = &self.scope.authoring {
            query.with_state(|state| {
                for (body, (node, site, role)) in std::mem::take(&mut state.owner_sites) {
                    if !state.charge(
                        1,
                        core::mem::size_of::<(
                            Origin,
                            filament_semantic_value::provenance::OccurrenceKey,
                        )>(),
                    ) {
                        return;
                    }
                    let node = match node {
                        NodeRef::Admitted(key) => key,
                        NodeRef::Pending(handle) => {
                            let Some(key) = self.settled_placeholders.get(&handle) else {
                                continue;
                            };
                            key.clone()
                        }
                    };
                    if let Some(origin) =
                        self.occurrences.first_origin(&node, role, |at| at == &site)
                    {
                        state.owners.insert(
                            body,
                            filament_semantic_value::provenance::OccurrenceKey::new(node, origin),
                        );
                    }
                }
                for (body, index) in std::mem::take(&mut state.owner_records) {
                    if !state.charge(
                        1,
                        core::mem::size_of::<(
                            Origin,
                            filament_semantic_value::provenance::OccurrenceKey,
                        )>(),
                    ) {
                        return;
                    }
                    let Some(record) = self.use_captures.records.get(index) else {
                        continue;
                    };
                    let (Some(node), Some(origin)) =
                        (record.node.admitted(), record.origin.clone())
                    else {
                        continue;
                    };
                    state.owners.insert(
                        body,
                        filament_semantic_value::provenance::OccurrenceKey::new(
                            node.clone(),
                            origin,
                        ),
                    );
                }
                for (binder, key) in &self.binders {
                    if !state.charge(
                        1,
                        core::mem::size_of::<(
                            BinderSite,
                            filament_semantic_value::provenance::OccurrenceKey,
                        )>(),
                    ) {
                        return;
                    }
                    let Some(origin) = self.occurrences.first_origin(
                        key,
                        OccurrenceRole::Expression,
                        |location| location == &binder.binder,
                    ) else {
                        continue;
                    };
                    state.binders.insert(
                        binder.clone(),
                        filament_semantic_value::provenance::OccurrenceKey::new(
                            key.clone(),
                            origin,
                        ),
                    );
                    if self.parameter_spans.contains_key(binder) {
                        if let filament_semantic_value::location::ExpressionOwner::Body {
                            index,
                            ..
                        } = &binder.binder.origin
                        {
                            if let Some(span) =
                                state.formal_tokens.get(&(*index, binder.slot)).copied()
                            {
                                if !state.charge(
                                    1,
                                    core::mem::size_of::<(
                                        super::authoring::Target,
                                        fsl_foundation::Span,
                                    )>(),
                                ) {
                                    return;
                                }
                                state
                                    .definitions
                                    .insert(super::authoring::Target::Binder(binder.clone()), span);
                            }
                        }
                    }
                }
            });
        }
        let protocol_members = self
            .protocol_members
            .into_iter()
            .map(|(name, members)| Ok((name, members.into_admitted(root)?)))
            .collect::<Result<_, SemanticCheckRefusal>>()?;
        // Ranked first, so collecting compares each key with one neighbour.
        let composites: BTreeMap<NodeKey, NodeKey> = super::key_order::sorted_by_key(
            self.composites
                .into_iter()
                .filter_map(|(declaration, node)| {
                    node.admitted().cloned().map(|node| (declaration, node))
                })
                .collect(),
            |(declaration, _)| declaration,
            self.exec.bounds(),
            self.exec.storage(),
        )
        .map_err(|stop| super::stage_exec::stop_refusal(root, &stop))?
        .into_iter()
        .collect();
        self.graph.composite_nodes = composites.clone();
        self.graph.collection_nodes = self
            .collection_facts
            .into_iter()
            .filter_map(|fact| {
                Some((
                    fact.node.admitted()?.clone(),
                    SourceCollection {
                        value_type: fact.value_type,
                        base: fact.base.admitted()?.clone(),
                        element: fact.element.admitted()?.clone(),
                        key: match &fact.key {
                            None => None,
                            Some(key) => Some(key.admitted()?.clone()),
                        },
                    },
                ))
            })
            .collect();
        Ok(Lowered {
            use_captures: self.use_captures,
            checked_node_keys,
            graph: self.graph,
            settled_placeholders: self.settled_placeholders,
            correspondence: self.correspondence,
            functions: self
                .functions
                .into_iter()
                .map(|node| node.and_then(|node| node.admitted().cloned()))
                .collect(),
            binders: self.binders,
            parameter_spans,
            source_parameter_nodes: self.source_parameter_nodes,
            source_value_member_nodes: self.source_value_member_nodes,
            source_result_nodes: self.source_result_nodes,
            population_nodes: self.population_nodes,
            // Ranked first, so collecting compares each key with one neighbour.
            composites,
            protocol_members,
            related_renames: self.related_renames,
            related_canonical_positions: self.related_canonical_positions,
            equality_producer_data: self.equality_producer_data,
            equality_producer_identities: self.equality_producer_identities,
            dispatch_producer_decisions: self.dispatch_producer_decisions,
            clause_populations: self.clause_populations,
        })
    }

    /// Preserve lowering's actual result; the arena index identifies a slot
    /// only inside this live body and never participates in its graph key.
    fn retain_checked_node(&mut self, node: CheckedNode<'_>, term: &LeafTerm) {
        let identity = node.body().identity();
        let owner = identity.lookup_key();
        let body = self
            .checked_body_keys
            .entry(owner)
            .or_insert_with(|| CheckedBodyKeys {
                owner: identity.clone(),
                length: node.body().len(),
                location: node.location().clone(),
                nodes: Vec::new(),
            });
        let reference = term.reference_target().cloned();
        if reference.as_ref().is_some_and(Self::pending) {
            self.pending_checked_node_keys
                .push((owner, body.nodes.len()));
        }
        body.nodes.push((node.id(), reference));
    }

    /// Resolve each new pending reference once, without revisiting keys
    /// retained by independent functions or earlier recursion groups.
    fn resolve_checked_node_keys(
        &mut self,
        mut resolve: impl FnMut(&NodeRef) -> Result<NodeRef, ()>,
    ) -> Result<(), SemanticCheckRefusal> {
        for (owner, index) in std::mem::take(&mut self.pending_checked_node_keys) {
            let Some(body) = self.checked_body_keys.get_mut(&owner) else {
                return Err(fault(&generated_location(), KeyFault::UnresolvedDraft));
            };
            let Some((_, Some(node))) = body.nodes.get_mut(index) else {
                return Err(fault(&body.location, KeyFault::UnresolvedDraft));
            };
            *node = resolve(node).map_err(|()| fault(&body.location, KeyFault::UnresolvedDraft))?;
        }
        Ok(())
    }

    fn finish_checked_node_keys(
        &mut self,
    ) -> Result<BTreeMap<filament_checked::BodyLookupKey, CheckedNodeKeys>, SemanticCheckRefusal>
    {
        let mut retained = BTreeMap::new();
        for (identity, body) in std::mem::take(&mut self.checked_body_keys) {
            let mut keys = vec![None; body.length];
            let mut seen = vec![false; body.length];
            for (id, reference) in body.nodes {
                let key = reference
                    .as_ref()
                    .map(|reference| {
                        reference
                            .admitted()
                            .cloned()
                            .ok_or_else(|| fault(&body.location, KeyFault::UnresolvedDraft))
                    })
                    .transpose()?;
                if seen[id.index()] && keys[id.index()] != key {
                    return Err(fault(&body.location, KeyFault::ExpressionIdentityConflict));
                }
                seen[id.index()] = true;
                keys[id.index()] = key;
            }
            retained.insert(
                identity,
                CheckedNodeKeys {
                    owner: body.owner,
                    keys,
                },
            );
        }
        Ok(retained)
    }

    /// Record an occurrence of `key`: a draft's waits until it is keyed.
    ///
    /// # Errors
    ///
    /// The kernel stop of minting the occurrence's origin, at `location`.
    fn record(
        &mut self,
        key: impl Into<NodeRef>,
        role: OccurrenceRole,
        location: Location,
    ) -> Result<(), SemanticCheckRefusal> {
        self.record_capture(key.into(), role, location, None)
            .map(|_| ())
    }

    fn record_capture(
        &mut self,
        key: NodeRef,
        role: OccurrenceRole,
        location: Location,
        selected: Option<usize>,
    ) -> Result<Option<OccurrenceOrigin>, SemanticCheckRefusal> {
        match key {
            NodeRef::Admitted(key) => {
                let exact = super::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage());
                let at = location.clone();
                self.occurrences
                    .record(key, role, location, exact)
                    .map(Some)
                    .map_err(|stop| super::stage_exec::stop_refusal(&at, &stop))
            }
            pending @ NodeRef::Pending(_) => {
                self.draft_occurrences
                    .push((pending, role, location, selected));
                Ok(None)
            }
        }
    }

    #[implements("FR-531-AC-65")]
    fn selected_record(
        &mut self,
        node: NodeRef,
        role: OccurrenceRole,
        location: &Location,
    ) -> Result<usize, SemanticCheckRefusal> {
        self.poll(location)?;
        let at = self.use_captures.records.len();
        let origin = self.record_capture(node.clone(), role, location.clone(), Some(at))?;
        self.use_captures
            .records
            .push(use_capture::Record { node, origin });
        Ok(at)
    }

    #[implements("FR-531-AC-65")]
    fn captured_edge(
        &mut self,
        record: Option<usize>,
        children: Vec<usize>,
        parts: Vec<(use_capture::FormulaPart, Option<usize>)>,
        location: &Location,
    ) -> Result<usize, SemanticCheckRefusal> {
        self.captured_edge_with_walk(record, children, parts, true, location)
    }

    #[implements("FR-531-AC-65")]
    fn captured_edge_with_walk(
        &mut self,
        record: Option<usize>,
        children: Vec<usize>,
        parts: Vec<(use_capture::FormulaPart, Option<usize>)>,
        follow_children: bool,
        location: &Location,
    ) -> Result<usize, SemanticCheckRefusal> {
        self.poll(location)?;
        let at = self.use_captures.edges.len();
        self.use_captures.edges.push(use_capture::Edge {
            record,
            children,
            parts,
            follow_children,
            interval: None,
        });
        Ok(at)
    }

    #[implements("FR-531-AC-65")]
    fn capture_owner(
        &mut self,
        claim: usize,
        direct: Vec<(
            filament_contract_model::CheckedUseLocationSlot,
            Option<usize>,
        )>,
        formula: Option<usize>,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        self.poll(location)?;
        self.use_captures.owners.push(use_capture::Owner {
            claim,
            direct,
            formula,
        });
        Ok(())
    }

    /// Record one occurrence of an admitted `key` at exactly `ordinal`
    /// ([`DeclarationOccurrences::record_at`]); `key` holding one there already is an
    /// internal fault.
    fn record_at(
        &mut self,
        key: NodeKey,
        role: OccurrenceRole,
        ordinal: u64,
        location: Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let at = location.clone();
        let exact = super::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage());
        self.occurrences
            .record_at(key.clone(), role, ordinal, location, exact)
            .map_err(|stop| super::stage_exec::stop_refusal(&at, &stop))?
            .map(|_| ())
            .map_err(|_| fault(&at, KeyFault::OccurrenceOrdinalTaken(key)))
    }

    /// The `Origin` of one `generated` occurrence of `frame`, the operation
    /// `(declaring, name)`'s frame node (FR-104 "Requirements", FR-104-AC-5;
    /// FR-105's `frame` row): the first call for a given operation mints it,
    /// and every later call naming the same operation returns the same
    /// `Origin`, in the caller's own dedup key -- never the frame node's
    /// key, since two unrelated operations can key one equal-content frame
    /// node and must still keep two records. [`Lowering::register_frame_occurrences`]
    /// calls this for every operation the unit's clauses name, in ascending
    /// (declaring `DeclarationKey`, name) order, before any clause is
    /// lowered, so the ordinal an operation's occurrence gets never depends
    /// on which clause names it first (SR-736 FND-008): a later, per-clause
    /// call only ever hits the cache below. State clauses are lowered after
    /// every function, so a frame node is never a pending draft in
    /// practice; that case is an internal fault, not a silent fallback.
    fn frame_occurrence(
        &mut self,
        declaring: EffectiveId,
        name: &str,
        frame: impl Into<NodeRef>,
        location: &Location,
    ) -> Result<OccurrenceOrigin, SemanticCheckRefusal> {
        let key = (declaring, name.to_owned());
        if let Some(origin) = self.frame_origins.get(&key) {
            return Ok(origin.clone());
        }
        let NodeRef::Admitted(frame) = frame.into() else {
            return Err(fault(location, KeyFault::UnresolvedDraft));
        };
        let exact = super::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage());
        let origin = self
            .occurrences
            .record(frame, OccurrenceRole::Generated, location.clone(), exact)
            .map_err(|stop| super::stage_exec::stop_refusal(location, &stop))?;
        self.frame_origins.insert(key, origin.clone());
        Ok(origin)
    }

    fn authoring_bound_parameter(&self, declaration: BinderSite, site: &Location, node: &NodeKey) {
        let Some(query) = &self.scope.authoring else {
            return;
        };
        query.with_state(|state| {
            use filament_semantic_value::provenance::OccurrenceKey;
            if !state.charge(1, core::mem::size_of::<(BinderSite, OccurrenceKey)>()) {
                return;
            }
            if let Some(origin) =
                self.occurrences
                    .first_origin(node, OccurrenceRole::Expression, |at| at == site)
            {
                state
                    .binders
                    .insert(declaration, OccurrenceKey::new(node.clone(), origin));
            }
        });
    }

    fn authoring_owner_site(
        &self,
        body: &Location,
        site: &Location,
        node: &NodeRef,
        role: OccurrenceRole,
    ) {
        let Some(query) = &self.scope.authoring else {
            return;
        };
        query.with_state(|state| {
            if state.charge(
                1,
                core::mem::size_of::<(Origin, NodeRef, Location, OccurrenceRole)>(),
            ) {
                state
                    .owner_sites
                    .insert(body.origin.clone(), (node.clone(), site.clone(), role));
            }
        });
    }

    fn authoring_formal(&self, site: &Location, slot: usize, node: &NodeKey, owner: usize) {
        let Some(query) = &self.scope.authoring else {
            return;
        };
        query.with_state(|state| {
            use filament_semantic_value::provenance::OccurrenceKey;
            if !state.charge(
                1,
                core::mem::size_of::<(BinderSite, OccurrenceKey, Origin, usize)>(),
            ) {
                return;
            }
            let Some(origin) =
                self.occurrences
                    .first_origin(node, OccurrenceRole::Expression, |at| at == site)
            else {
                return;
            };
            state.binders.insert(
                super::authoring::binding_site(site, slot),
                OccurrenceKey::new(node.clone(), origin),
            );
            state.owner_records.insert(site.origin.clone(), owner);
        });
    }

    fn authoring_body(
        &self,
        body: &Location,
        owner: usize,
        formals: impl Iterator<Item = BinderSite>,
    ) {
        let Some(query) = &self.scope.authoring else {
            return;
        };
        query.with_state(|state| {
            if !state.charge(1, core::mem::size_of::<(Origin, usize)>()) {
                return;
            }
            state.owner_records.insert(body.origin.clone(), owner);
            for (slot, declaration) in formals.enumerate() {
                if !state.charge(1, core::mem::size_of::<(BinderSite, BinderSite)>()) {
                    return;
                }
                state
                    .binder_aliases
                    .insert(super::authoring::binding_site(body, slot), declaration);
            }
        });
    }

    /// Record `key` as the parameter node of the binder at `site`: a
    /// draft's waits until it is keyed.
    fn record_binder(&mut self, site: BinderSite, key: impl Into<NodeRef>) {
        match key.into() {
            NodeRef::Admitted(key) => {
                self.binders.insert(site, key);
            }
            pending @ NodeRef::Pending(_) => self.draft_binders.push((site, pending)),
        }
    }

    /// Whether `node` is a local handle of a placeholder or a draft.
    fn pending(node: &NodeRef) -> bool {
        matches!(node, NodeRef::Pending(_))
    }

    /// A new placeholder.
    fn placeholder(&mut self) -> NodeRef {
        let handle = self.fresh_handle();
        self.placeholders.insert(handle, None);
        NodeRef::Pending(handle)
    }

    /// A fresh local handle that names no admitted node.
    fn fresh_handle(&mut self) -> PlaceholderId {
        let handle = PlaceholderId::new(self.placeholder_count as usize);
        self.placeholder_count += 1;
        handle
    }

    /// [`Self::insert_ref`] for a node that names no pending handle: the
    /// admitted key.
    fn insert(
        &mut self,
        location: &Location,
        node_tag: NodeTag,
        semantic_form: &'static str,
        semantic_type: Option<NodeKey>,
        declaration: Option<Vec<Identifier>>,
        body: BodyTerm,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let node = self.insert_ref(
            location,
            node_tag,
            semantic_form,
            semantic_type.map(NodeRef::from),
            declaration,
            body,
        )?;
        require_admitted(node, location)
    }

    /// Key an unowned or source-declared node and add it to the graph: a
    /// node with a `declaration` carries the unit's `SourceOwner`.
    fn insert_ref(
        &mut self,
        location: &Location,
        node_tag: NodeTag,
        semantic_form: &'static str,
        semantic_type: Option<NodeRef>,
        declaration: Option<Vec<Identifier>>,
        body: BodyTerm,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let owner = declaration.as_ref().map(|segments| {
            let source_owner = segments
                .iter()
                .rev()
                .find_map(|segment| self.source_owners.get(segment.as_str()))
                .unwrap_or(&self.owner);
            Owner::Source(source_owner.clone())
        });
        self.insert_node(
            location,
            NodeContent {
                owner_model: None,
                node_tag,
                semantic_form,
                semantic_type,
                declaration,
                owner,
                body,
            },
        )
    }

    /// Key a model-owned node (FR-094): `owner`, no `declaration`.
    fn insert_owned_ref(
        &mut self,
        location: &Location,
        node_tag: NodeTag,
        semantic_form: &'static str,
        semantic_type: Option<NodeRef>,
        owner: Owner,
        body: BodyTerm,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        self.insert_node(
            location,
            NodeContent {
                owner_model: None,
                node_tag,
                semantic_form,
                semantic_type,
                declaration: None,
                owner: Some(owner),
                body,
            },
        )
    }

    /// Add a node to the graph under its admitted structural key. A node
    /// naming a pending handle is a draft until [`Self::settle`] admits it.
    fn insert_node(
        &mut self,
        location: &Location,
        content: NodeContent,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        self.poll(location)?;
        let mut names_pending = content.semantic_type.as_ref().is_some_and(Self::pending);
        content
            .body
            .for_each_ref(&mut |named| names_pending |= Self::pending(named));
        if names_pending {
            // Admitted by `settle`; until then a local handle names the draft.
            if let Some(handle) = self.draft_index.get(&content) {
                return Ok(NodeRef::Pending(*handle));
            }
            let handle = self.fresh_handle();
            self.draft_index.insert(content.clone(), handle);
            self.drafts.insert(
                handle,
                Draft {
                    location: location.clone(),
                    content,
                },
            );
            return Ok(NodeRef::Pending(handle));
        }
        let key = self.admitted_node_key(location, &content)?;
        if let hash_map::Entry::Vacant(slot) = self.graph.nodes.entry(key.clone()) {
            slot.insert(SemanticNode {
                key: key.clone(),
                recursion: None,
                nominal: None,
                content,
            });
        }
        Ok(NodeRef::Admitted(key))
    }

    /// [`Self::insert_node`] for content that names no pending handle: the
    /// admitted key.
    pub(super) fn insert_content_key(
        &mut self,
        location: &Location,
        content: NodeContent,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let node = self.insert_node(location, content)?;
        require_admitted(node, location)
    }

    /// The structural key of an unpended `content`: equal content is one
    /// node; a declared node is keyed by its declaration's path (and its
    /// `owner_model`, [`declaration_key`]), any other by its closed tag and
    /// semantic form alone. Repeats of one path take
    /// the next unused ordinal, so a key's size never depends on how deep
    /// its operands nest (QSL-381: no depth cap, and a key that nested its
    /// operands' keys would cost memory quadratic in a chain's depth).
    fn admitted_node_key(
        &mut self,
        location: &Location,
        content: &NodeContent,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        if let Some(key) = self.node_index.get(content) {
            return Ok(key.clone());
        }
        // The reader keys a model-owned node under its model's identity (a
        // node owner of kind `model` names the package its key belongs to).
        let package = match &content.owner {
            Some(Owner::Model(owner)) => owner.identity().to_owned(),
            _ => self.package_name.clone(),
        };
        let mut operands = derived_operands(content, self.exact()).map_err(stopped(location))?;
        if (content.node_tag, content.semantic_form) == (NodeTag::TimedModel, "clock_constraint") {
            for operand in &mut operands {
                if let filament_exact::PathSegment::Node(key) = operand {
                    if let Some(settled) = self.place_final.get(key) {
                        *key = settled.clone();
                    }
                }
            }
        }
        let key = self.mint_key(location, |ordinal, bounds, storage| {
            match &content.declaration {
                Some(names) => declaration_key(
                    &package,
                    names,
                    content.owner_model.as_ref(),
                    ordinal,
                    bounds,
                    storage,
                ),
                None => super::derived_node_key(
                    &package,
                    content.node_tag,
                    content.semantic_form,
                    copy_operands(&operands, bounds)?,
                    ordinal,
                    bounds,
                    storage,
                ),
            }
        })?;
        self.node_index.insert(content.clone(), key.clone());
        Ok(key)
    }

    /// Mint the first unused key of one structural path, `build` forming the
    /// key at an ordinal: 0 unless the same package and path repeat.
    fn mint_key(
        &mut self,
        location: &Location,
        build: impl Fn(
            u64,
            &filament_exact::Bounds,
            &filament_exact::StorageBudget,
        ) -> Result<NodeKey, filament_exact::Stop>,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let invalid = stopped(location);
        let base = build(0, self.exec.bounds(), self.exec.storage()).map_err(&invalid)?;
        let next = self.ordinals.entry(base.clone()).or_insert(0);
        loop {
            let ordinal = *next;
            *next += 1;
            let key = if ordinal == 0 {
                base.clone()
            } else {
                build(ordinal, self.exec.bounds(), self.exec.storage()).map_err(&invalid)?
            };
            // A dimension or unit key is held by the unit table whether or
            // not its node is in the graph yet, so no other node takes it.
            if !self.graph.nodes.contains_key(&key) && self.units.nominal_node(&key).is_none() {
                return Ok(key);
            }
        }
    }

    /// The admitted keys of one recursion group's members, in member order.
    /// A declared member is keyed by its [`declaration_key`]; any other
    /// member takes the sole declared member's path, or, among several, the
    /// anchor's (least declared member's) declaration segments with no
    /// operand; the producer's ordinal tells the members apart. A group
    /// with no declared member has no anchor, which is an internal fault.
    #[implements("FR-383-AC-24")]
    fn admitted_group_keys(
        &mut self,
        members: &[&Draft],
        location: &Location,
    ) -> Result<Vec<NodeKey>, SemanticCheckRefusal> {
        let package = self.package_name.clone();
        let mut keys: Vec<Option<NodeKey>> = Vec::with_capacity(members.len());
        for draft in members {
            keys.push(match &draft.content.declaration {
                Some(names) => {
                    Some(self.mint_key(&draft.location, |ordinal, bounds, storage| {
                        declaration_key(
                            &package,
                            names,
                            draft.content.owner_model.as_ref(),
                            ordinal,
                            bounds,
                            storage,
                        )
                    })?)
                }
                None => None,
            });
        }
        // The group's anchor is its least declared member, so the keys do
        // not depend on the order the members are declared in. The pinned
        // reader (filament-contract-model `validate_recursion`) requires every
        // undeclared member's path to equal the sole declared member's path.
        let anchor = keys
            .iter()
            .zip(members)
            .filter_map(|(key, draft)| {
                Some((key.as_ref()?, draft.content.declaration.as_deref()?, draft))
            })
            .min_by(|left, right| left.0.cmp(right.0));
        let (_, anchor_names, anchor) =
            anchor.ok_or_else(|| fault(location, KeyFault::InvalidGroup))?;
        let anchor_owner = (keys.iter().flatten().count() == 1)
            .then_some(anchor.content.owner_model.as_ref())
            .flatten();
        let mut admitted = Vec::with_capacity(members.len());
        for (draft, key) in members.iter().zip(&keys) {
            admitted.push(match key {
                Some(key) => key.clone(),
                None => self.mint_key(&draft.location, |ordinal, bounds, storage| {
                    declaration_key(
                        &package,
                        anchor_names,
                        anchor_owner,
                        ordinal,
                        bounds,
                        storage,
                    )
                })?,
            });
        }
        Ok(admitted)
    }

    // ------------------------------------------------------------------
    // FR-092 type nodes
    // ------------------------------------------------------------------

    /// A builtin `scalar_type` node: its own semantic type, empty body.
    fn scalar(
        &mut self,
        form: &'static str,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let node = self.insert_ref(
            location,
            NodeTag::ScalarType,
            form,
            None,
            None,
            BodyTerm::aggregate(Vec::new()),
        )?;
        require_admitted(node, location)
    }

    /// An integer literal typed at the builtin `Integer` node (T2).
    fn integer_literal(
        &mut self,
        value: Integer,
        location: &Location,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let integer = self.scalar("integer", location)?;
        let value = self.exact().retain(value).map_err(stopped(location))?;
        Ok(LeafTerm::literal(integer, LiteralValue::Integer(value)))
    }

    /// [`Self::integer_literal`] of a bounded copy of `value`.
    fn copied_integer_literal(
        &mut self,
        value: &Integer,
        location: &Location,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let value = self.exact().copy(value).map_err(stopped(location))?;
        self.integer_literal(value, location)
    }

    /// The `literal` node of the `Integer` `value`, a slot term of a timed
    /// clause naming one held slot of a collection.
    pub(super) fn slot_literal_node(
        &mut self,
        value: u64,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let integer = self.scalar("integer", location)?;
        let value = self
            .exact()
            .retain(Integer::from(value))
            .map_err(stopped(location))?;
        let node = self.insert_ref(
            location,
            NodeTag::Value,
            "literal",
            Some(integer.clone().into()),
            None,
            BodyTerm::literal_node(integer.into(), LiteralValue::Integer(value)),
        )?;
        require_admitted(node, location)
    }

    /// A text literal typed at the builtin text scalar node (T3).
    fn text_literal(
        &mut self,
        value: &str,
        location: &Location,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let text = self.scalar("text", location)?;
        // Generated type metadata can be the only use of the builtin Text
        // scalar in an expression-only unit; root it at that source use.
        if !self.occurrences.has(text.clone()) {
            self.record(text.clone(), OccurrenceRole::Generated, location.clone())?;
        }
        Ok(LeafTerm::literal(
            text,
            LiteralValue::Text(value.to_owned()),
        ))
    }

    /// A `bounded_domain` node over `base` with `bindings`.
    fn bounded(
        &mut self,
        form: &'static str,
        base: impl Into<NodeRef>,
        bindings: Vec<(&'static str, LeafTerm)>,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let members = bindings
            .into_iter()
            .map(|(name, value)| MemberTerm::bound(name, value))
            .collect();
        self.insert_ref(
            location,
            NodeTag::BoundedDomain,
            form,
            Some(base.into()),
            None,
            BodyTerm::aggregate(members),
        )
    }

    /// The FR-092 type node of `value_type`, built without native
    /// recursion: each `option`, collection and declared
    /// composite still being built is a [`TypeFrame`] on an explicit stack,
    /// so a long composite chain costs heap, not stack. Nodes are built,
    /// charged and refused in the order a depth-first recursive build would
    /// reach them, so every key is the recursive build's key.
    pub(crate) fn type_ref<'v>(
        &mut self,
        value_type: &'v ValueType,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal>
    where
        'a: 'v,
    {
        let open = self.composites_in_progress.len();
        let built = self.build_type_node(value_type, location);
        if built.is_err() {
            // The composites a refusal left mid-build are no longer being
            // built.
            for declaration in self.composites_in_progress.drain(open..) {
                self.composites_open.remove(&declaration);
            }
        }
        let node = built?;
        if matches!(value_type, ValueType::Float(_)) {
            if let Some(key) = node.admitted() {
                if !self.occurrences.has(key.clone()) {
                    self.record(key.clone(), OccurrenceRole::Generated, location.clone())?;
                }
            }
        }
        Ok(node)
    }

    /// [`Self::type_node`] for a type that names no pending handle: the
    /// admitted key.
    pub(crate) fn type_node<'v>(
        &mut self,
        value_type: &'v ValueType,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal>
    where
        'a: 'v,
    {
        let node = self.type_ref(value_type, location)?;
        require_admitted(node, location)
    }

    /// [`Self::type_ref`]'s loop: descend into a type, or hand a built
    /// node's key to the frame waiting for it.
    fn build_type_node<'v>(
        &mut self,
        value_type: &'v ValueType,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal>
    where
        'a: 'v,
    {
        let mut frames: Vec<TypeFrame<'v>> = Vec::new();
        let mut step = TypeStep::Descend(value_type);
        loop {
            step = match step {
                TypeStep::Descend(value_type) => self.descend(value_type, location, &mut frames)?,
                TypeStep::Built(key) => match frames.pop() {
                    None => return Ok(key),
                    Some(TypeFrame::Option) => TypeStep::Built(self.option_type(key, location)?),
                    Some(TypeFrame::Collection(collection)) => {
                        TypeStep::Built(self.collection_type(collection, key, location)?)
                    }
                    Some(TypeFrame::Map(map, map_key)) => {
                        TypeStep::Built(self.map_type(map, map_key, key, location)?)
                    }
                    Some(TypeFrame::MapKey(map)) => {
                        frames.push(TypeFrame::Map(map, key));
                        TypeStep::Descend(map.values())
                    }
                    Some(TypeFrame::Composite(mut composite)) => {
                        composite.accept(key);
                        self.advance(composite, location, &mut frames)?
                    }
                },
            };
        }
    }

    /// Start `value_type`'s node: a type with no type inside it
    /// is built now; an `option`, a collection or a composite not yet built
    /// pushes its frame and descends into its first inner type.
    #[implements("FSpec-FR-322-AC-480")]
    fn descend<'v>(
        &mut self,
        value_type: &'v ValueType,
        location: &Location,
        frames: &mut Vec<TypeFrame<'v>>,
    ) -> Result<TypeStep<'v>, SemanticCheckRefusal>
    where
        'a: 'v,
    {
        // A step identity type has its own protocol node; its opaque
        // runtime shape is not an authored tuple declaration.
        if let ValueType::Composite(declaration) = value_type {
            if let Some(kind) = crate::check::step_read::identity_of_key(declaration) {
                return self.step_identity_type(kind, location).map(TypeStep::Built);
            }
        }
        let key = match value_type {
            ValueType::Option(payload) => {
                frames.push(TypeFrame::Option);
                return Ok(TypeStep::Descend(payload));
            }
            ValueType::Collection(collection) => {
                frames.push(TypeFrame::Collection(collection));
                return Ok(TypeStep::Descend(collection.element()));
            }
            ValueType::Map(map) => {
                // FSpec FR-322 "Derived type forms": the `key` binding is
                // the node of the map's declared key type (FR-386), built
                // before the value type. A key nests no type, so this
                // builds one node and recurses no deeper.
                // A String key, the only key a package map has (FR-357), is
                // the bare Text scalar node: Contract IR reads a map row's
                // key node as that scalar (FSpec FR-322). Any other key type
                // is built by this loop, under a `MapKey` frame.
                if matches!(map.key(), ValueType::String) {
                    let key = NodeRef::from(self.scalar("text", location)?);
                    frames.push(TypeFrame::Map(map, key));
                    return Ok(TypeStep::Descend(map.values()));
                }
                frames.push(TypeFrame::MapKey(map));
                return Ok(TypeStep::Descend(map.key()));
            }
            ValueType::Composite(declaration) => {
                return match self.open_composite(declaration.clone(), location)? {
                    OpenComposite::Built(key) => Ok(TypeStep::Built(key)),
                    OpenComposite::Open(composite) => self.advance(composite, location, frames),
                };
            }
            ValueType::Boolean => self.scalar("boolean", location).map(NodeRef::from),
            ValueType::Integer => self.scalar("integer", location).map(NodeRef::from),
            ValueType::Int(interval) => {
                let base = self.scalar("integer", location)?;
                let min = self.copied_integer_literal(interval.lower(), location)?;
                let max = self.copied_integer_literal(interval.upper(), location)?;
                let node = self.bounded(
                    "integer_range",
                    base,
                    vec![("min", min), ("max", max)],
                    location,
                )?;
                let key = require_admitted(node.clone(), location)?;
                let interval = interval
                    .checked_copy(self.exec.bounds(), self.exec.storage())
                    .map_err(stopped(location))?;
                self.graph.integer_intervals.insert(interval, key);
                Ok(node)
            }
            ValueType::Rational(domain) => {
                let base = self.scalar("rational", location)?;
                let numerator_min =
                    self.copied_integer_literal(domain.numerator().lower(), location)?;
                let numerator_max =
                    self.copied_integer_literal(domain.numerator().upper(), location)?;
                let denominator_min =
                    self.copied_integer_literal(domain.denominator().lower(), location)?;
                let denominator_max =
                    self.copied_integer_literal(domain.denominator().upper(), location)?;
                self.bounded(
                    "rational_range",
                    base,
                    vec![
                        ("numerator_min", numerator_min),
                        ("numerator_max", numerator_max),
                        ("denominator_min", denominator_min),
                        ("denominator_max", denominator_max),
                    ],
                    location,
                )
            }
            ValueType::Decimal(decimal) => {
                let base = self.scalar("decimal", location)?;
                let coefficient_min = self.copied_integer_literal(decimal.lower(), location)?;
                let coefficient_max = self.copied_integer_literal(decimal.upper(), location)?;
                let scale_min =
                    self.integer_literal(Integer::from(u64::from(decimal.min_scale())), location)?;
                let scale_max =
                    self.integer_literal(Integer::from(u64::from(decimal.max_scale())), location)?;
                let rounding = self.text_literal(decimal.rounding().as_str(), location)?;
                self.bounded(
                    "decimal_range",
                    base,
                    vec![
                        ("coefficient_min", coefficient_min),
                        ("coefficient_max", coefficient_max),
                        ("scale_min", scale_min),
                        ("scale_max", scale_max),
                        ("rounding", rounding),
                    ],
                    location,
                )
            }
            ValueType::Float(float) => {
                let form = match float.width() {
                    filament_exact::IeeeWidth::Binary32 => "float32",
                    filament_exact::IeeeWidth::Binary64 => "float64",
                };
                let base = self.scalar(form, location)?;
                let rounding = self.text_literal(float.rounding().as_str(), location)?;
                self.bounded(
                    "float_rounding",
                    base,
                    vec![("rounding", rounding)],
                    location,
                )
            }
            ValueType::Text(text) => {
                let base = self.scalar("text", location)?;
                let min = self.integer_literal(Integer::from(text.min()), location)?;
                let max = self.integer_literal(Integer::from(text.max()), location)?;
                let profile = self.text_literal(text.profile().as_str(), location)?;
                self.bounded(
                    "text_bounds",
                    base,
                    vec![("min", min), ("max", max), ("text_profile", profile)],
                    location,
                )
            }
            ValueType::Enum(shape) => {
                // FR-092 rule 1: an enum type is its FSpec nominal
                // declaration node, `value::enumeration`'s key.
                let scope: &'a Scope = self.scope;
                if let Some(binding) = scope.enum_binding_of(shape) {
                    Ok(NodeRef::from(binding.declaration.key()))
                } else if let Some(variant) = scope.variant_type_of(shape) {
                    // FR-360 item 12: a model variant type is its
                    // `model`/`variant_type` node.
                    self.variant_type_nodes(variant, location)
                        .map(NodeRef::from)
                } else {
                    Err(refuse(
                        location,
                        CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
                    ))
                }
            }
            ValueType::Quantity(unit) => self
                .quantity_type(unit.clone(), location)
                .map(NodeRef::from),
            ValueType::CarriedQuantity(carried) => self
                .carried_quantity_type(carried, location)
                .map(NodeRef::from),
            ValueType::BoundedQuantity(bounded) => self
                .bounded_quantity_type(bounded, location)
                .map(NodeRef::from),
            ValueType::Reference(target) => self
                .reference_type(target.clone(), location)
                .map(NodeRef::from),
            // FR-230-AC-71: the clock-place reference is its own native
            // scalar node, never a reference to an object type.
            ValueType::ClockReference => {
                self.scalar("clock_reference", location).map(NodeRef::from)
            }
            // FR-094: a `Population<T>[N]` node is built from its binding's
            // resolved type form ([`Self::binder_type`]); the checked type
            // alone carries no `T`.
            ValueType::Population(_) => Err(fault(location, KeyFault::UntargetedPopulation)),
            // FR-056: the native String, UUID and Timestamp each a distinct
            // bare scalar node, as a record or event field carries them.
            ValueType::String => self.scalar("string", location).map(NodeRef::from),
            ValueType::Uuid => self.scalar("uuid", location).map(NodeRef::from),
            ValueType::Timestamp => self.scalar("timestamp", location).map(NodeRef::from),
            ValueType::Bytes => self.scalar("bytes", location).map(NodeRef::from),
            ValueType::JsonObject => self.scalar("json_object", location).map(NodeRef::from),
        }?;
        Ok(TypeStep::Built(key))
    }

    /// The node of a map's key type `key`: the one node a map's `key` binding
    /// and a map slot's selector (FR-230 "Clock collections", AC-62) both
    /// name. A String key is the bare Text scalar node.
    pub(crate) fn map_key_node<'v>(
        &mut self,
        key: &'v ValueType,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal>
    where
        'a: 'v,
    {
        match key {
            ValueType::String => Ok(NodeRef::from(self.scalar("text", location)?)),
            other => self.build_type_node(other, location),
        }
    }

    /// The `option` node over the payload node `payload`.
    fn option_type(
        &mut self,
        payload: NodeRef,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        self.insert_ref(
            location,
            NodeTag::CompositeType,
            "option",
            None,
            None,
            BodyTerm::aggregate(vec![MemberTerm::reference_node(payload)]),
        )
    }

    /// `collection`'s bounded node over the element node `element`.
    fn collection_type(
        &mut self,
        collection: &CollectionType,
        element: NodeRef,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let base = self.insert_ref(
            location,
            NodeTag::CompositeType,
            collection_form(collection.kind()),
            None,
            None,
            BodyTerm::aggregate(vec![MemberTerm::reference_node(element.clone())]),
        )?;
        // An unbounded `K<T>` is its composite node alone: it has no
        // `collection_bounds` domain (ADR-014 N-3), which is the form IR's
        // `requires-bound` reads as unbounded.
        let node = match collection.bound() {
            None => base.clone(),
            Some(bound) => {
                let min = self.integer_literal(Integer::from(bound.minimum()), location)?;
                let max = self.integer_literal(Integer::from(bound.maximum()), location)?;
                self.bounded(
                    "collection_bounds",
                    base.clone(),
                    vec![("min", min), ("max", max)],
                    location,
                )?
            }
        };
        let exact = self.exact();
        let copied = collection
            .checked_copy(exact.bounds(), exact.storage())
            .and_then(|copy| exact.retain(copy))
            .map_err(stopped(location))?;
        self.unsettled_collections.push(self.collection_facts.len());
        self.collection_facts.push(CollectionFact {
            node: node.clone(),
            base,
            element,
            key: None,
            value_type: ValueType::Collection(copied),
        });
        Ok(node)
    }

    /// `map`'s bounded node over its key node `key` and value node `value`
    /// (FSpec FR-322 "Derived type forms": the `key` then `value` bindings of
    /// a self-typed `composite_type`/`map`, with the bounds, when declared,
    /// in a separate `collection_bounds` domain).
    fn map_type(
        &mut self,
        map: &MapType,
        key: NodeRef,
        value: NodeRef,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let base = self.insert_ref(
            location,
            NodeTag::CompositeType,
            "map",
            None,
            None,
            BodyTerm::aggregate(vec![
                MemberTerm::binding(
                    "key",
                    BindingValue::Leaf(LeafTerm::reference_node(key.clone())),
                ),
                MemberTerm::binding(
                    "value",
                    BindingValue::Leaf(LeafTerm::reference_node(value.clone())),
                ),
            ]),
        )?;
        let node = match map.bound() {
            None => base.clone(),
            Some(bound) => {
                let min = self.integer_literal(Integer::from(bound.minimum()), location)?;
                let max = self.integer_literal(Integer::from(bound.maximum()), location)?;
                self.bounded(
                    "collection_bounds",
                    base.clone(),
                    vec![("min", min), ("max", max)],
                    location,
                )?
            }
        };
        let exact = self.exact();
        let copied = map
            .checked_copy(exact.bounds(), exact.storage())
            .and_then(|copy| exact.retain(copy))
            .map_err(stopped(location))?;
        self.unsettled_collections.push(self.collection_facts.len());
        self.collection_facts.push(CollectionFact {
            node: node.clone(),
            base,
            element: value,
            key: Some(key),
            value_type: ValueType::Map(copied),
        });
        Ok(node)
    }

    /// Start the declared record or tuple `declaration`: its node
    /// if it is built, its placeholder if it is being built (it reached
    /// itself), or its open frame.
    #[implements("FR-093-AC-80")]
    #[ix_trace_rs::string_edge]
    fn open_composite<'v>(
        &mut self,
        declaration: NodeKey,
        location: &Location,
    ) -> Result<OpenComposite<'v>, SemanticCheckRefusal>
    where
        'a: 'v,
    {
        if let Some(key) = self.composites.get(&declaration) {
            return Ok(OpenComposite::Built(key.clone()));
        }
        // Selected model record, tuple value type and event declarations use
        // their model-owned node identity, never a source `composite_type`.
        if let Some(model_record) = self.model_record_declaration(declaration.clone(), location)? {
            let key = self.model_node(&model_record, location)?;
            // The record has no checked occurrence of its own: root it at the
            // `model` declaration that selects its package, as a relationship
            // is. The selecting declaration is the model that holds the
            // record, not a part of its display name.
            let alias = self
                .models
                .iter()
                .find(|model| model.record(&model_record).is_some())
                .and_then(|model| model.alias())
                .ok_or_else(|| fault(location, KeyFault::UnknownDeclaration(model_record.clone())))?
                .to_owned();
            self.record(
                key.clone(),
                OccurrenceRole::Generated,
                type_declaration(&alias),
            )?;
            let model_node_key = key.clone();
            let key = NodeRef::Admitted(key);
            self.composites.insert(declaration.clone(), key.clone());
            if let Some(composite) = self
                .scope
                .types()
                .composite(&declaration, self.exec.bounds(), self.exec.storage())
                .map_err(stopped(location))?
            {
                if let CompositeShape::Record(fields) = composite.shape() {
                    for field in fields {
                        let value_node = self.type_node(field.value_type(), location)?;
                        self.record_selected_model_type(&value_node, &type_declaration(&alias));
                        self.source_value_member_nodes.insert(
                            (model_node_key.clone(), field.name().to_owned()),
                            value_node,
                        );
                    }
                }
            }
            self.model_union_payloads(
                &model_record,
                &declaration,
                &model_node_key,
                &alias,
                location,
            )?;
            return Ok(OpenComposite::Built(key));
        }
        let scope: &'a Scope = self.scope;
        let Some(composite) = scope
            .types()
            .composite(&declaration, self.exec.bounds(), self.exec.storage())
            .map_err(stopped(location))?
        else {
            return Err(refuse(
                location,
                CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
            ));
        };
        if self.composites_open.contains(&declaration) {
            // FR-092: a record reaching itself is in a recursion group; a
            // placeholder names it until its node is built.
            if let Some(placeholder) = self.composite_placeholders.get(&declaration) {
                return Ok(OpenComposite::Built(placeholder.clone()));
            }
            let placeholder = self.placeholder();
            self.composite_placeholders
                .insert(declaration, placeholder.clone());
            return Ok(OpenComposite::Built(placeholder));
        }
        let name = qualified_name(composite.name(), location, self.exact())?;
        self.composites_in_progress.push(declaration.clone());
        self.composites_open.insert(declaration.clone());
        let shape = composite.shape();
        let members = match shape {
            CompositeShape::Record(fields) => fields.len(),
            CompositeShape::Tuple(positions) => positions.len(),
            CompositeShape::Union(members) => members.len(),
        };
        // Plan records are generated by the synthesis declaration;
        // they have no separately authored record declaration.
        let site = if declaration.package() == super::plan_value::PLAN_PACKAGE {
            location.clone()
        } else {
            type_declaration(composite.name())
        };
        Ok(OpenComposite::Open(CompositeFrame {
            declaration,
            name,
            site,
            shape,
            members: Vec::with_capacity(members),
            awaiting: None,
            payload: Vec::new(),
        }))
    }

    /// Descend into `composite`'s next field or position, or, when every
    /// member is built, finish its node.
    fn advance<'v>(
        &mut self,
        mut composite: CompositeFrame<'v>,
        location: &Location,
        frames: &mut Vec<TypeFrame<'v>>,
    ) -> Result<TypeStep<'v>, SemanticCheckRefusal> {
        let at = composite.members.len();
        let shape: &'v CompositeShape = composite.shape;
        let next = match shape {
            CompositeShape::Record(fields) => fields.get(at).map(|field| {
                composite.awaiting = Some(field);
                (field.value_type(), field.presence())
            }),
            CompositeShape::Tuple(positions) => positions
                .get(at)
                .map(|position| (position, Presence::Required)),
            CompositeShape::Union(members) => {
                return self.advance_union(composite, members, location, frames);
            }
        };
        let Some((value_type, presence)) = next else {
            return Ok(TypeStep::Built(self.close_composite(composite, location)?));
        };
        frames.push(TypeFrame::Composite(composite));
        Ok(match presence {
            Presence::Required => TypeStep::Descend(value_type),
            // An optional field's member is the `option` node over its
            // declared type, one level further down.
            Presence::Optional => {
                frames.push(TypeFrame::Option);
                TypeStep::Descend(value_type)
            }
        })
    }

    /// Descend into the next payload type of the union `composite` being
    /// built, closing each member whose payload is built as one binding of
    /// the member's name over the references to its payload type nodes
    /// (FSpec FR-440 "Union type node"), and finishing the node once every
    /// member is closed.
    fn advance_union<'v>(
        &mut self,
        mut composite: CompositeFrame<'v>,
        members: &'v [UnionMemberDeclaration],
        location: &Location,
        frames: &mut Vec<TypeFrame<'v>>,
    ) -> Result<TypeStep<'v>, SemanticCheckRefusal> {
        loop {
            let Some(member) = members.get(composite.members.len()) else {
                return Ok(TypeStep::Built(self.close_composite(composite, location)?));
            };
            match member.positions().get(composite.payload.len()) {
                Some(value_type) => {
                    frames.push(TypeFrame::Composite(composite));
                    return Ok(TypeStep::Descend(value_type));
                }
                None => {
                    let payload = std::mem::take(&mut composite.payload);
                    composite.members.push(MemberTerm::binding(
                        member.identifier(),
                        BindingValue::Group(GroupTerm::references_nodes(payload)),
                    ));
                }
            }
        }
    }

    /// Key the composite whose every member is built, and settle once no
    /// composite or function is still open.
    fn close_composite(
        &mut self,
        composite: CompositeFrame<'_>,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let CompositeFrame {
            declaration,
            name,
            site,
            shape,
            members,
            ..
        } = composite;
        if let Some(closed) = self.composites_in_progress.pop() {
            self.composites_open.remove(&closed);
        }
        let form = match shape {
            CompositeShape::Record(_) => "record",
            CompositeShape::Tuple(_) => "tuple",
            CompositeShape::Union(_) => "union",
        };
        let key = self.insert_ref(
            location,
            NodeTag::CompositeType,
            form,
            None,
            Some(name),
            BodyTerm::aggregate(members),
        )?;
        // FR-322: a node carrying `declaration` has a `declaration`
        // occurrence.
        self.record(key.clone(), OccurrenceRole::Declaration, site)?;
        if let Some(NodeRef::Pending(placeholder)) =
            self.composite_placeholders.remove(&declaration)
        {
            self.placeholders.insert(placeholder, Some(key.clone()));
        }
        self.composites.insert(declaration.clone(), key.clone());
        self.unsettled_composites.push(declaration.clone());
        if self.composites_in_progress.is_empty()
            && !self.functions_open
            && !self.deferred_mixed_settlement
        {
            self.settle()?;
        }
        Ok(self.composites.get(&declaration).cloned().unwrap_or(key))
    }

    /// A declared record or tuple's node: its `declaration` and the unit's
    /// `owner`, one binding per field (record) or one reference per position
    /// (tuple).
    fn composite_type_node(
        &mut self,
        declaration: NodeKey,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        self.type_ref(&ValueType::Composite(declaration), location)
    }

    /// The node of the declared composite `declaration` (FR-092-AC-12): its
    /// checked type node's id.
    #[implements("FR-092-AC-12", "FR-096-AC-25")]
    pub(crate) fn composite_node(
        &mut self,
        declaration: NodeKey,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let location = self
            .scope
            .types()
            .composite(&declaration, self.exec.bounds(), self.exec.storage())
            .map_err(stopped(&generated_location()))?
            .filter(|_| declaration.package() == self.package_name)
            .map_or_else(generated_location, |composite| {
                type_declaration(composite.name())
            });
        let node = self.composite_type_node(declaration, &location)?;
        require_admitted(node, &location)
    }

    /// Build the admitted enum `binding`'s declaration node and one node
    /// per member (FR-092 rule 1), each keyed by its FSpec nominal preimage:
    /// the keys admission retained, which every enum type and enum literal
    /// already names. The declaration carries its qualified name and a
    /// `declaration` occurrence at the declared name (FR-322).
    pub(crate) fn enum_nodes(&mut self, binding: &EnumBinding) -> Result<(), SemanticCheckRefusal> {
        self.enum_nodes_at(binding, type_declaration(&binding.name))
    }

    fn enum_nodes_at(
        &mut self,
        binding: &EnumBinding,
        site: Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let declaration = binding.declaration.key();
        let name = identifiers(
            binding
                .declaration
                .qualified_declaration()
                .iter()
                .map(String::as_str),
            &site,
            self.exact(),
        )?;
        let owner = self
            .source_owners
            .get(&binding.name)
            .cloned()
            .unwrap_or_else(|| self.owner.clone());
        let qualified_declaration = binding
            .declaration
            .qualified_declaration()
            .iter()
            .map(|segment| segment.as_str().into())
            .collect();
        let inserted = self.insert_nominal(
            &site,
            declaration.clone(),
            NodeContent {
                owner_model: None,
                node_tag: NodeTag::ScalarType,
                semantic_form: "enum",
                semantic_type: None,
                declaration: Some(name),
                owner: Some(Owner::Source(owner.clone())),
                body: BodyTerm::aggregate(Vec::new()),
            },
            Some(NominalPayload::Enum(EnumPayload::of(
                &binding.declaration.preimage(),
            ))),
        )?;
        // Two bindings of one admitted declaration are one node, declared
        // once; its row comes from the binding that built the node, so the
        // row's owner is the node's owner.
        if inserted {
            self.record(
                declaration.clone(),
                OccurrenceRole::Declaration,
                site.clone(),
            )?;
            self.graph.source_enum_declarations.insert(
                declaration.clone(),
                SourceEnumDeclaration {
                    owner,
                    qualified_declaration,
                },
            );
        }
        for member in &binding.members {
            let key = self.enum_member_node(&site, declaration.clone(), member)?;
            self.graph
                .source_enum_members
                .entry(key)
                .or_insert_with(|| SourceEnumMember {
                    declaration_key: declaration.clone(),
                    case: member.case().into(),
                });
        }
        Ok(())
    }

    /// The `value`/`enum_value` node of `member`, a case of the enumeration
    /// node `declaration` (FR-092 rule 1, FR-360 item 12): keyed by its FSpec
    /// nominal preimage over `declaration` and the exact case name.
    pub(crate) fn enum_member_node(
        &mut self,
        location: &Location,
        declaration: NodeKey,
        member: &EnumValue,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let key = crate::value::enumeration::enum_value_key_in(
            &self.package_name,
            &declaration,
            member.case(),
            self.exec.bounds(),
            self.exec.storage(),
        )
        .map_err(stopped(location))?;
        self.insert_nominal(
            location,
            key.clone(),
            NodeContent {
                owner_model: None,
                node_tag: NodeTag::Value,
                semantic_form: "enum_value",
                semantic_type: Some(declaration.clone().into()),
                declaration: None,
                owner: None,
                body: BodyTerm::literal(
                    declaration.clone(),
                    LiteralValue::Enum(member.case().to_owned()),
                ),
            },
            None,
        )?;
        Ok(key)
    }

    /// Add the node `content` under its admitted structural `key` and return
    /// the key. Nodes are identified by `key` alone, never by their content:
    /// a key already in the graph is left as it is.
    pub(super) fn insert_declared_node(
        &mut self,
        location: &Location,
        key: NodeKey,
        content: NodeContent,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        self.insert_nominal(location, key.clone(), content, None)?;
        Ok(key)
    }

    /// Add the nominal node `key`, whose content is `content`, to the graph,
    /// and whether it was not there yet. A key already in the graph is left
    /// as it is.
    fn insert_nominal(
        &mut self,
        location: &Location,
        key: NodeKey,
        content: NodeContent,
        nominal: Option<NominalPayload>,
    ) -> Result<bool, SemanticCheckRefusal> {
        self.poll(location)?;
        match self.graph.nodes.entry(key.clone()) {
            hash_map::Entry::Occupied(slot) => {
                let held = &slot.get().content;
                if held.node_tag == content.node_tag && held.semantic_form == content.semantic_form
                {
                    Ok(false)
                } else {
                    Err(fault(location, KeyFault::NominalKeyClash(key)))
                }
            }
            hash_map::Entry::Vacant(slot) => {
                slot.insert(SemanticNode {
                    key,
                    recursion: None,
                    nominal,
                    content,
                });
                Ok(true)
            }
        }
    }

    /// The law of `role`, or the FR-093 refusal.
    fn law(
        &self,
        role: LawRole,
        location: &Location,
    ) -> Result<OperationLaw, SemanticCheckRefusal> {
        let definition = match role {
            LawRole::TextProfile => Some(DefinitionRole::TextProfile.reference()),
            LawRole::IeeeProfile => self
                .scope
                .ieee_profile
                .as_ref()
                .map(|profile| profile.definition().clone()),
            LawRole::IntegerDivision => self.scope.integer_division.map(|selection| {
                let role = match selection.profile() {
                    filament_exact::DivisionProfile::Euclidean => {
                        DefinitionRole::IntegerDivisionEuclidean
                    }
                    filament_exact::DivisionProfile::Floor => DefinitionRole::IntegerDivisionFloor,
                    filament_exact::DivisionProfile::Truncating => {
                        DefinitionRole::IntegerDivisionTruncating
                    }
                };
                role.reference()
            }),
            LawRole::ProtocolProfile => self.protocol_profile.cloned(),
            LawRole::TemporalProfile => None,
        };
        definition
            .map(|definition| OperationLaw { role, definition })
            .ok_or_else(|| refuse(location, CheckCause::MissingSelection { role }))
    }

    /// The `leaves` of an operation whose catalog entry names `source`.
    fn leaves(
        &mut self,
        source: LeafSource<'_>,
        location: &Location,
    ) -> Result<Vec<OperationLeaf>, SemanticCheckRefusal> {
        let compared = match source {
            LeafSource::Compared(value_type) => Some(value_type),
            LeafSource::ResultInner(value_type) => match value_type {
                ValueType::Collection(collection)
                    if collection.kind() != CollectionKind::Sequence =>
                {
                    Some(collection.element())
                }
                _ => None,
            },
        };
        let Some(compared) = compared else {
            return Ok(Vec::new());
        };
        // The walk completes, or refuses on the node limit or the work
        // budget, before any leaf's law is read (FR-093 "Text leaves";
        // FR-397 structural IEEE equality).
        let mut walk = LeafWalk {
            types: self.scope.types(),
            location,
            exec: &mut *self.exec,
            reach: &mut self.profile_leaf_reach,
            stack: Vec::new(),
            prefixes: Vec::new(),
            leaves: Vec::new(),
            open: Vec::new(),
            entered_at: HashMap::new(),
            budget: self.node_budget,
            limit: self.node_limit,
        };
        walk.run(compared)?;
        self.node_budget = walk.budget;
        let found = std::mem::take(&mut walk.leaves);
        let paths = found
            .iter()
            .map(|(node, _)| walk.path(*node, location))
            .collect::<Result<Vec<_>, _>>()?;
        found
            .into_iter()
            .zip(paths)
            .map(|((_, leaf), path)| {
                Ok(match leaf {
                    Leaf::Text(profile) => OperationLeaf {
                        path,
                        laws: vec![self.law(LawRole::TextProfile, location)?],
                        mode: Some(OperationMode::TextProfile(profile)),
                    },
                    Leaf::Float => OperationLeaf {
                        path,
                        laws: vec![self.law(LawRole::IeeeProfile, location)?],
                        mode: None,
                    },
                    Leaf::Recursion(entered) => OperationLeaf {
                        path: {
                            let mut path = path;
                            path.push(LeafSegment::Recursion(entered));
                            path
                        },
                        laws: Vec::new(),
                        mode: None,
                    },
                })
            })
            .collect()
    }

    // ------------------------------------------------------------------
    // FR-092 parameter and function nodes
    // ------------------------------------------------------------------

    /// The type node of a binder of `value_type`: for a `Population<T>[N]`
    /// binding, the FR-094 node over `target`, its resolved `T`.
    fn binder_ref(
        &mut self,
        value_type: &ValueType,
        target: Option<EffectiveId>,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        match (value_type, target) {
            (ValueType::Population(maximum), Some(target)) => self
                .population_type(target, *maximum, location)
                .map(NodeRef::from),
            _ => self.type_ref(value_type, location),
        }
    }

    /// [`Self::binder_ref`] for a type that names no pending handle.
    fn binder_type(
        &mut self,
        value_type: &ValueType,
        target: Option<EffectiveId>,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let node = self.binder_ref(value_type, target, location)?;
        require_admitted(node, location)
    }

    /// [`Self::parameter_ref`] over an admitted type node: the admitted key.
    fn parameter(
        &mut self,
        name: &str,
        level: usize,
        semantic_type: NodeKey,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let node = self.parameter_ref(name, level, semantic_type.into(), location)?;
        require_admitted(node, location)
    }

    /// A binder's parameter node: `value`/`parameter`, typed at its binder's
    /// type node `semantic_type`, its body binding its name and level.
    fn parameter_ref(
        &mut self,
        name: &str,
        level: usize,
        semantic_type: NodeRef,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let name_literal = self.text_literal(name, location)?;
        let level_literal = self.integer_literal(Integer::from(level), location)?;
        let key = self.insert_ref(
            location,
            NodeTag::Value,
            "parameter",
            Some(semantic_type.clone()),
            None,
            BodyTerm::aggregate(vec![
                MemberTerm::bound("name", name_literal),
                MemberTerm::bound("level", level_literal),
            ]),
        )?;
        if let Some(protocol) = &self.active_protocol {
            self.protocol_binder_keys
                .entry(protocol.clone())
                .or_default()
                .push(filament_checked::construct::checked_protocol_binder_key(
                    name.to_owned(),
                    level,
                    None,
                    require_admitted(key.clone(), location)?,
                    require_admitted(semantic_type, location)?,
                ));
        }
        self.record(key.clone(), OccurrenceRole::Expression, location.clone())?;
        Ok(key)
    }

    /// Lower and key the functions of `group`, each with its index. The
    /// functions of a recursive group name each other by placeholders until
    /// every one is built, then [`Self::settle`] keys them.
    pub(crate) fn function_group(
        &mut self,
        group: &FunctionGroup,
        functions: &[FunctionInput<'_>],
    ) -> Vec<SemanticCheckRefusal> {
        let mut refusals = Vec::new();
        let mut placeholders = Vec::new();
        if group.recursive {
            self.functions_open = true;
            for index in &group.members {
                let placeholder = self.placeholder();
                if let Some(slot) = self.functions.get_mut(*index) {
                    *slot = Some(placeholder.clone());
                    self.unsettled_functions.push(*index);
                }
                if let NodeRef::Pending(handle) = placeholder {
                    placeholders.push(handle);
                }
            }
        }
        for (position, (index, function)) in group.members.iter().zip(functions).enumerate() {
            match self.function(*index, function) {
                Ok(key) => {
                    if let Some(placeholder) = placeholders.get(position) {
                        self.placeholders.insert(*placeholder, Some(key));
                    }
                }
                Err(refusal) => refusals.push(refusal),
            }
        }
        self.functions_open = false;
        if !self.deferred_mixed_settlement && !self.has_unresolved_function_placeholders() {
            if let Err(refusal) = self.settle() {
                refusals.push(refusal);
            }
        }
        refusals
    }

    fn has_unresolved_function_placeholders(&self) -> bool {
        self.unsettled_functions.iter().any(|index| {
            self.functions
                .get(*index)
                .and_then(Option::as_ref)
                .and_then(|node| match node {
                    NodeRef::Pending(placeholder) => self.placeholders.get(placeholder),
                    NodeRef::Admitted(_) => None,
                })
                .is_some_and(Option::is_none)
        })
    }

    /// Open every function and protocol name in a mixed recursion component
    /// before any member is lowered, so protocol bodies and function bodies
    /// can refer to one another through drafts.
    pub(crate) fn begin_mixed_cycle(&mut self, protocols: &[usize], functions: &[usize]) {
        self.functions_open = true;
        for &index in protocols {
            let placeholder = self.placeholder();
            self.protocol_keys[index] = protocol::ProtocolKey::Keyed(placeholder);
            self.unsettled_protocols.push(index);
        }
        for &index in functions {
            let placeholder = self.placeholder();
            if let Some(slot) = self.functions.get_mut(index) {
                *slot = Some(placeholder);
                self.unsettled_functions.push(index);
            }
        }
    }

    /// Lower one function group inside an already-open mixed cycle. Its
    /// placeholders were installed by [`Self::begin_mixed_cycle`]; settlement
    /// waits until all protocols and functions in the component are built.
    pub(crate) fn function_group_in_cycle(
        &mut self,
        group: &FunctionGroup,
        functions: &[FunctionInput<'_>],
    ) -> Vec<SemanticCheckRefusal> {
        let mut refusals = Vec::new();
        for (index, function) in group.members.iter().zip(functions) {
            let placeholder = self.functions.get(*index).cloned().flatten();
            match self.function(*index, function) {
                Ok(key) => {
                    if let Some(NodeRef::Pending(placeholder)) = placeholder {
                        if self.placeholders.contains_key(&placeholder) {
                            self.placeholders.insert(placeholder, Some(key));
                        }
                    }
                }
                Err(refusal) => refusals.push(refusal),
            }
        }
        refusals
    }

    /// Settle the open mixed function/protocol component after all its
    /// members have been lowered.
    pub(crate) fn settle_mixed_cycle(&mut self, defer: bool) -> Result<(), SemanticCheckRefusal> {
        self.functions_open = false;
        self.deferred_mixed_settlement |= defer;
        if self.deferred_mixed_settlement {
            Ok(())
        } else {
            self.settle()
        }
    }

    /// Key every draft (FR-092 "Recursion groups"), once nothing is open:
    /// each strongly connected component of the drafts' names, in
    /// dependency order, a single draft by its own preimage and a recursion
    /// group by the group order. Then every key recorded under a draft or a
    /// placeholder becomes the node's key.
    #[implements("FR-531-AC-65")]
    fn settle(&mut self) -> Result<(), SemanticCheckRefusal> {
        let placeholders = std::mem::take(&mut self.placeholders);
        let drafts = std::mem::take(&mut self.drafts);
        self.draft_index.clear();
        let occurrences = std::mem::take(&mut self.draft_occurrences);
        let draft_binders = std::mem::take(&mut self.draft_binders);
        let unsettled_functions = std::mem::take(&mut self.unsettled_functions);
        let unsettled_protocols = std::mem::take(&mut self.unsettled_protocols);
        let unsettled_composites = std::mem::take(&mut self.unsettled_composites);
        let unsettled_collections = std::mem::take(&mut self.unsettled_collections);
        self.composite_placeholders.clear();
        let mut aliases = BTreeMap::new();
        for (placeholder, built) in placeholders {
            match built {
                Some(built) => {
                    aliases.insert(placeholder, built);
                }
                // A placeholder's function or record refused, and that
                // refusal is already reported: the package has no graph.
                None => return Ok(()),
            }
        }
        let alias = |node: &NodeRef| match node {
            NodeRef::Pending(handle) => {
                aliases.get(handle).cloned().unwrap_or_else(|| node.clone())
            }
            NodeRef::Admitted(_) => node.clone(),
        };
        let handles: Vec<PlaceholderId> = drafts.keys().copied().collect();
        let drafts: Vec<Draft> = drafts.into_values().collect();
        let position: HashMap<PlaceholderId, usize> = handles
            .iter()
            .enumerate()
            .map(|(position, handle)| (*handle, position))
            .collect();
        let mut graph_refusal = None;
        let edges: Vec<Vec<usize>> = drafts
            .iter()
            .enumerate()
            .map(|(at, draft)| {
                if let Err(refusal) = poll(self.exec, &draft.location) {
                    graph_refusal = Some(refusal);
                    return Vec::new();
                }
                let mut named = Vec::new();
                let mut visit = |node: &NodeRef| {
                    if graph_refusal.is_some() {
                        return;
                    }
                    if let Err(refusal) = poll(self.exec, &drafts[at].location) {
                        graph_refusal = Some(refusal);
                        return;
                    }
                    if let NodeRef::Pending(handle) = alias(node) {
                        if let Some(target) = position.get(&handle) {
                            named.push(*target);
                        }
                    }
                };
                if let Some(ref semantic_type) = draft.content.semantic_type {
                    visit(semantic_type);
                }
                draft.content.body.for_each_ref(&mut visit);
                named
            })
            .collect();
        if let Some(refusal) = graph_refusal {
            return Err(refusal);
        }
        let mut resolved: HashMap<PlaceholderId, NodeKey> = HashMap::new();
        // A name of a draft that is keyed nowhere: dependency order keys
        // every draft outside a component before the component.
        let unresolved = |location: &Location| fault(location, KeyFault::UnresolvedDraft);
        let components =
            strongly_connected_with_poll(&edges, |node| poll(self.exec, &drafts[node].location))?;
        for component in components {
            let members: Vec<PlaceholderId> = component.iter().map(|at| handles[*at]).collect();
            let member_set: HashSet<PlaceholderId> = members.iter().copied().collect();
            // Names outside the component take their keys; names inside it
            // stay the members' handles; other keys are not drafts.
            let mut stranded = false;
            let mut substitute = |node: &NodeRef| {
                let node = alias(node);
                match node {
                    NodeRef::Pending(handle) if member_set.contains(&handle) => node,
                    NodeRef::Pending(handle) => {
                        if let Some(resolved) = resolved.get(&handle) {
                            NodeRef::Admitted(resolved.clone())
                        } else {
                            stranded |= position.contains_key(&handle);
                            node
                        }
                    }
                    NodeRef::Admitted(_) => node,
                }
            };
            let mut bodies: Vec<BodyTerm> = Vec::with_capacity(component.len());
            for at in &component {
                let body = drafts[*at]
                    .content
                    .body
                    .map_refs(&mut substitute)
                    .map_err(|refusal| preimage_refusal(&drafts[*at].location, refusal))?;
                bodies.push(body);
            }
            let types: Vec<Option<NodeRef>> = component
                .iter()
                .map(|at| {
                    drafts[*at]
                        .content
                        .semantic_type
                        .as_ref()
                        .map(&mut substitute)
                })
                .collect();
            if stranded {
                return Err(unresolved(&drafts[component[0]].location));
            }
            let recursive =
                component.len() > 1 || component.first().is_some_and(|at| edges[*at].contains(at));
            if recursive {
                self.key_group(
                    &component,
                    &drafts,
                    &members,
                    &bodies,
                    &types,
                    &mut resolved,
                )?;
            } else if let (Some(at), Some(body), Some(semantic_type)) =
                (component.first(), bodies.into_iter().next(), types.first())
            {
                let draft = &drafts[*at];
                let key = self.insert_node(
                    &draft.location,
                    NodeContent {
                        owner_model: draft.content.owner_model.clone(),
                        node_tag: draft.content.node_tag,
                        semantic_form: draft.content.semantic_form,
                        semantic_type: semantic_type.clone(),
                        declaration: draft.content.declaration.clone(),
                        owner: draft.content.owner.clone(),
                        body,
                    },
                )?;
                let NodeRef::Admitted(key) = key else {
                    return Err(unresolved(&draft.location));
                };
                if self
                    .peeked_declarations
                    .get(&handles[*at])
                    .is_some_and(|peeked| *peeked != key)
                {
                    return Err(fault(&draft.location, KeyFault::InvalidGroup));
                }
                resolved.insert(handles[*at], key);
            }
        }
        // Every draft is keyed now: a key that still names one is a fault.
        let resolve = |node: &NodeRef| match alias(node) {
            NodeRef::Pending(handle) => match resolved.get(&handle) {
                Some(resolved) => Ok(NodeRef::Admitted(resolved.clone())),
                None => Err(()),
            },
            admitted @ NodeRef::Admitted(_) => Ok(admitted),
        };
        let root = generated_location();
        // A key an earlier settle resolved names no draft or placeholder of
        // this one, so only the keys written since then can change.
        for index in unsettled_functions {
            if let Some(Some(node)) = self.functions.get_mut(index) {
                *node = resolve(node).map_err(|()| unresolved(&root))?;
            }
        }
        for index in unsettled_protocols {
            if let Some(protocol::ProtocolKey::Keyed(key)) = self.protocol_keys.get_mut(index) {
                *key = resolve(key).map_err(|()| unresolved(&root))?;
            }
        }
        for members in self.protocol_members.values_mut() {
            members.clause = resolve(&members.clause).map_err(|()| unresolved(&root))?;
            if let Some(terminal) = &members.terminal {
                members.terminal = Some(resolve(terminal).map_err(|()| unresolved(&root))?);
            }
            for node in members.nodes.values_mut() {
                *node = resolve(node).map_err(|()| unresolved(&root))?;
            }
        }
        for declaration in unsettled_composites {
            if let Some(node) = self.composites.get_mut(&declaration) {
                *node = resolve(node).map_err(|()| unresolved(&root))?;
            }
        }
        for index in unsettled_collections {
            if let Some(fact) = self.collection_facts.get_mut(index) {
                fact.node = resolve(&fact.node).map_err(|()| unresolved(&root))?;
                fact.base = resolve(&fact.base).map_err(|()| unresolved(&root))?;
                fact.element = resolve(&fact.element).map_err(|()| unresolved(&root))?;
                if let Some(key) = &fact.key {
                    fact.key = Some(resolve(key).map_err(|()| unresolved(&root))?);
                }
            }
        }
        for (node, role, location, selected) in occurrences {
            let node = resolve(&node).map_err(|()| unresolved(&location))?;
            let origin = self.record_capture(node.clone(), role, location.clone(), None)?;
            if let Some(at) = selected {
                let record = self
                    .use_captures
                    .records
                    .get_mut(at)
                    .ok_or_else(|| unresolved(&location))?;
                record.node = node;
                record.origin = origin;
            }
        }
        for (site, node) in draft_binders {
            let node = resolve(&node).map_err(|()| unresolved(&site.binder))?;
            self.record_binder(site, node);
        }
        self.resolve_checked_node_keys(resolve)?;
        self.settled_placeholders.extend(resolved);
        Ok(())
    }

    /// Key the recursion group `component` of `drafts`, whose members are
    /// named by `handles` and whose names outside the group are keyed in
    /// `bodies` and `types`, and add its nodes. Two groups' members with
    /// equal keys refuse (FR-092 "Groups that collide").
    fn key_group(
        &mut self,
        component: &[usize],
        drafts: &[Draft],
        handles: &[PlaceholderId],
        bodies: &[BodyTerm],
        types: &[Option<NodeRef>],
        resolved: &mut HashMap<PlaceholderId, NodeKey>,
    ) -> Result<(), SemanticCheckRefusal> {
        let members: Vec<&Draft> = component.iter().map(|at| &drafts[*at]).collect();
        let Some(first) = members.first() else {
            return Ok(());
        };
        // FR-092: a function in a recursion group is a `recursive_function`.
        let forms: Vec<&'static str> = members
            .iter()
            .map(|draft| {
                if draft.content.node_tag == NodeTag::Function {
                    "recursive_function"
                } else {
                    draft.content.semantic_form
                }
            })
            .collect();
        let member_admitted: Vec<NodeKey> = self.admitted_group_keys(&members, &first.location)?;
        let member_keys: BTreeMap<PlaceholderId, NodeKey> = handles
            .iter()
            .zip(&member_admitted)
            .map(|(handle, key)| (*handle, key.clone()))
            .collect();
        let mut to_key = |node: &NodeRef| match node {
            NodeRef::Pending(handle) => member_keys
                .get(handle)
                .cloned()
                .map_or_else(|| node.clone(), NodeRef::Admitted),
            NodeRef::Admitted(_) => node.clone(),
        };
        let group: std::sync::Arc<[NodeKey]> = member_admitted.clone().into();
        for (at, draft) in members.iter().enumerate() {
            let key = member_admitted[at].clone();
            let body = bodies[at]
                .map_refs(&mut to_key)
                .map_err(|refusal| preimage_refusal(&draft.location, refusal))?;
            let semantic_type = types[at].as_ref().map(to_key);
            self.graph
                .nodes
                .entry(key.clone())
                .or_insert_with(|| SemanticNode {
                    key: key.clone(),
                    recursion: Some(NodeRecursion {
                        ordinal: at,
                        size: members.len(),
                        members: group.clone(),
                    }),
                    nominal: None,
                    content: NodeContent {
                        owner_model: draft.content.owner_model.clone(),
                        node_tag: draft.content.node_tag,
                        semantic_form: forms[at],
                        semantic_type,
                        declaration: draft.content.declaration.clone(),
                        owner: draft.content.owner.clone(),
                        body,
                    },
                });
            if self
                .peeked_declarations
                .get(&handles[at])
                .is_some_and(|peeked| *peeked != key)
            {
                return Err(fault(&draft.location, KeyFault::InvalidGroup));
            }
            resolved.insert(handles[at], key);
        }
        Ok(())
    }

    /// Lower and key `function`, whose callees outside its group are
    /// already lowered.
    pub(crate) fn function(
        &mut self,
        index: usize,
        function: &FunctionInput<'_>,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let mut parameters = Vec::with_capacity(function.parameters.len());
        for (level, (name, value_type)) in function.parameters.iter().enumerate() {
            let target = function.population_targets.get(level).cloned().flatten();
            let type_key = self.binder_ref(value_type, target, function.location)?;
            let key = self.parameter_ref(name, level, type_key.clone(), function.location)?;
            if let Some(span) = function.parameter_spans.and_then(|spans| spans.get(level)) {
                self.parameter_spans.insert(
                    BinderSite {
                        binder: function.location.clone(),
                        slot: level,
                    },
                    *span,
                );
            }
            self.record(
                type_key.clone(),
                OccurrenceRole::Type,
                function.location.clone(),
            )?;
            self.record_binder(
                BinderSite {
                    binder: function.location.clone(),
                    slot: level,
                },
                key.clone(),
            );
            parameters.push(Binder {
                slot: level,
                parameter: key,
                semantic_type: type_key,
            });
        }
        let result = self.binder_ref(
            function.result,
            function.result_population_target.clone(),
            function.location,
        )?;
        self.record(
            result.clone(),
            OccurrenceRole::Type,
            function.location.clone(),
        )?;
        let mut members = vec![MemberTerm::binding(
            FUNCTION_PARAMETERS,
            BindingValue::Group(GroupTerm::references_nodes(
                parameters.iter().map(|binder| binder.parameter.clone()),
            )),
        )];
        let mut binders = Binders::new(function.body_slots, &parameters);
        let body = self.expression(function.body, &mut binders)?;
        // FSpec FR-290, FR-484: the Boolean clause of a source-declared
        // function is its Boolean body `expression` node, claimed at roles
        // `claim` and `declaration`.
        let clause = if function.clause.is_none()
            && *function.result == ValueType::Boolean
            && !matches!(
                function.body.kind(),
                NodeKind::Literal(_)
                    | NodeKind::Local(_)
                    | NodeKind::ProtocolReference { .. }
                    | NodeKind::NamedPopulation { .. }
            ) {
            // Only an `expression` node carries the clause. A node keyed
            // already must be tagged so; a draft member of a recursion group
            // is resolved to its application, an `expression`, later.
            match body.reference_target() {
                Some(NodeRef::Admitted(key))
                    if self
                        .graph
                        .nodes
                        .get(key)
                        .is_none_or(|node| node.node_tag() == NodeTag::Expression) =>
                {
                    Some(NodeRef::Admitted(key.clone()))
                }
                Some(pending @ NodeRef::Pending(_)) => Some(pending.clone()),
                _ => None,
            }
        } else {
            None
        };
        members.push(MemberTerm::bound(FUNCTION_BODY, body));
        if let Some(measure) = function.measure {
            let mut binders = Binders::new(function.measure_slots, &parameters);
            let measure = self.expression(measure, &mut binders)?;
            members.push(MemberTerm::bound("decreases", measure));
        }
        let semantic_form = match function.kind {
            fsl_forms::DeclarationKind::Predicate => "predicate",
            fsl_forms::DeclarationKind::Function => "pure_function",
        };
        let key = match function.clause {
            // FR-094: a clause function carries its declaration's
            // `ModelOwner`, no `declaration` and a trailing `clause`
            // binding; it has no source `declaration` occurrence. Its one
            // occurrence is `generated`, at its own body, which FR-096
            // resolves to the clause or body the function was built from
            // (FR-302), so emission places it.
            Some(clause) => {
                let (owner, clause) = self.clause_owner(clause, function.location)?;
                members.push(clause);
                let body = BodyTerm::aggregate(members);
                let key = if let Some(path) = &function
                    .clause
                    .and_then(|clause| clause.source_declaration.as_ref())
                {
                    self.insert_ref(
                        function.location,
                        NodeTag::Function,
                        semantic_form,
                        Some(result),
                        Some(identifiers(
                            path.iter().map(String::as_str),
                            function.location,
                            self.exact(),
                        )?),
                        body,
                    )?
                } else {
                    self.insert_owned_ref(
                        function.location,
                        NodeTag::Function,
                        semantic_form,
                        Some(result),
                        owner,
                        body,
                    )?
                };
                self.record(
                    key.clone(),
                    if function
                        .clause
                        .is_some_and(|clause| clause.source_declaration.is_some())
                    {
                        OccurrenceRole::Declaration
                    } else {
                        OccurrenceRole::Generated
                    },
                    function.location.clone(),
                )?;
                key
            }
            None => {
                let declaration = qualified_name(function.name, function.location, self.exact())?;
                let key = self.insert_ref(
                    function.location,
                    NodeTag::Function,
                    semantic_form,
                    Some(result),
                    Some(declaration),
                    BodyTerm::aggregate(members),
                )?;
                self.record(
                    key.clone(),
                    OccurrenceRole::Declaration,
                    function.location.clone(),
                )?;
                key
            }
        };
        if let Some(clause) = clause {
            self.record(
                clause.clone(),
                OccurrenceRole::Claim,
                function.location.clone(),
            )?;
            self.record(
                clause,
                OccurrenceRole::Declaration,
                function.location.clone(),
            )?;
        }
        let placeholder = self.functions.get(index).cloned().flatten();
        if let Some(slot) = self.functions.get_mut(index) {
            *slot = Some(key.clone());
            self.unsettled_functions.push(index);
        }
        if let Some(NodeRef::Pending(placeholder)) = placeholder {
            if self.placeholders.contains_key(&placeholder) {
                self.placeholders.insert(placeholder, Some(key.clone()));
            }
        }
        Ok(key)
    }

    // ------------------------------------------------------------------
    // FR-093 expression lowering
    // ------------------------------------------------------------------

    /// Bind `slot` to a new parameter node at the next level, typed at the
    /// type node `semantic_type`; the caller pops it after lowering its
    /// scope.
    fn bind(
        &mut self,
        binders: &mut Binders<'_>,
        slot: Slot,
        semantic_type: impl Into<NodeRef>,
        location: &Location,
    ) -> Result<String, SemanticCheckRefusal> {
        let semantic_type = semantic_type.into();
        let name = binders.slot_names.get(slot).cloned().ok_or_else(|| {
            refuse(
                location,
                CheckCause::NodePreimage(NodeKeyRefusal::EmptyBindingName),
            )
        })?;
        let level = binders.scope.len();
        let parameter = self.parameter_ref(&name, level, semantic_type.clone(), location)?;
        self.record_binder(
            BinderSite {
                binder: location.clone(),
                slot,
            },
            parameter.clone(),
        );
        binders.push(Binder {
            slot,
            parameter,
            semantic_type,
        });
        Ok(name)
    }

    /// The type node of checked `node`'s value: a local read's is its
    /// binder's, so a `Population<T>[N]` binding keeps its `T`.
    fn value_type_node(
        &mut self,
        node: CheckedNode<'_>,
        binders: &Binders<'_>,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        if let NodeKind::Local(slot) = node.kind() {
            if let Some(binder) = binders.find(*slot) {
                return Ok(binder.semantic_type.clone());
            }
        }
        self.type_ref(self.scope.facts.lowered_value_type(node), node.location())
    }

    /// The model package names an unparameterized floating field by its
    /// scalar type. Preserve that identity for its projection and for IEEE
    /// negation, whose checked result has the operand's type node.
    fn lowering_type_ref(
        &mut self,
        node: CheckedNode<'_>,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let node = under_pre(node);
        let source_type =
            self.type_ref(self.scope.facts.lowered_value_type(node), node.location())?;
        let Some(scalar) = float_member_scalar(self.scope, node) else {
            return Ok(source_type);
        };
        // Equality provenance retains the checked exact-mode source type even
        // though the model member's wire type is scalar.
        if let Some(key) = source_type.admitted() {
            if !self.occurrences.has(key.clone()) {
                self.record(
                    key.clone(),
                    OccurrenceRole::Generated,
                    node.location().clone(),
                )?;
            }
        }
        self.scalar(scalar, node.location()).map(NodeRef::from)
    }

    /// The literal term of `operand` where the floating equality `node` is
    /// authored, `operand` is a float constant and `other`, the operand it is
    /// compared with, is typed at a bare float scalar node: a float model
    /// member read, through `pre` and one negation. The constant is typed at
    /// that same node, since FSpec FR-322's `float` schedule joins two
    /// operands of one type node. `None` for any other operand, which lowers
    /// at its own checked type; so does an operand of the `numericEqual`
    /// intrinsic, which records no equality decision.
    fn member_compared_literal(
        &mut self,
        node: CheckedNode<'_>,
        operand: CheckedNode<'_>,
        other: CheckedNode<'_>,
    ) -> Result<Option<LeafTerm>, SemanticCheckRefusal> {
        if self.scope.facts.equality_producer(node).is_none() {
            return Ok(None);
        }
        let NodeKind::Literal(CheckedLiteral(value @ Value::Float(_))) = operand.kind() else {
            return Ok(None);
        };
        // A negation takes its operand's type node (`Self::application`).
        let other = match other.kind() {
            NodeKind::Negate(negated) => other.at(*negated),
            _ => other,
        };
        let Some(scalar) = float_member_scalar(self.scope, under_pre(other)) else {
            return Ok(None);
        };
        self.literal_as(operand, value, operand.value_type(), Some(scalar))
            .map(Some)
    }

    /// Key an application node for checked `node` and return a reference to
    /// it.
    #[implements("FR-495-AC-25", "FR-531-AC-65")]
    fn captured_application(
        &mut self,
        node: CheckedNode<'_>,
        operator: Operator,
        operation: Operation,
        arguments: Vec<CapturedMember>,
    ) -> Result<CapturedLeaf, SemanticCheckRefusal> {
        let children = arguments
            .iter()
            .filter_map(|argument| argument.edge)
            .collect();
        let arguments: Vec<MemberTerm> = arguments
            .into_iter()
            .map(|argument| argument.term)
            .collect();
        let lowered_type = self.scope.facts.lowered_value_type(node);
        let control_range = if matches!(node.kind(), NodeKind::If { .. }) {
            let children = node.children().into_iter().skip(1);
            let mut first_matching_range = None;
            let mut narrowed_result = None;
            for (child, argument) in children.zip(arguments.iter().skip(1)) {
                let NodeKind::Coerce(_, interval) = child.kind() else {
                    continue;
                };
                if child.value_type() != node.value_type() {
                    continue;
                }

                if first_matching_range.is_none() {
                    first_matching_range = Some((child, interval));
                }
                if let Some(result_type) = self.narrow_application_result_type(argument) {
                    narrowed_result = Some(result_type);
                    break;
                }
            }

            if let Some(result_type) = narrowed_result {
                Some(result_type)
            } else if let Some((child, interval)) = first_matching_range {
                {
                    let interval = interval
                        .checked_copy(self.exec.bounds(), self.exec.storage())
                        .map_err(stopped(child.location()))?;
                    Some(self.type_node(&ValueType::Int(interval), child.location())?)
                }
            } else {
                None
            }
        } else {
            None
        };
        let result_type = if let Some(key) = control_range {
            NodeRef::from(key)
        } else if matches!(lowered_type, ValueType::Float(_)) {
            match node.kind() {
                NodeKind::Negate(operand) => self.lowering_type_ref(node.at(*operand))?,
                _ => self.lowering_type_ref(node)?,
            }
        } else if lowered_type == node.value_type() {
            self.lowering_type_ref(node)?
        } else {
            // The application lowers at the Integer node, so its checked
            // interval has no edge from it. Only an integer division keeps
            // that interval, for its requirement bound; any other node
            // (an `if`, a `case`, a read of a division-bound local) must not
            // build an interval type node nothing names, for no occurrence
            // places it (FR-495-AC-25).
            if matches!(node.kind(), NodeKind::IntegerDivision { .. })
                && matches!(node.value_type(), ValueType::Int(_))
            {
                let checked_type = self.type_ref(node.value_type(), node.location())?;
                if let Some(key) = checked_type.admitted() {
                    if !self.occurrences.has(key.clone()) {
                        // An inferred interval may have no incoming graph
                        // edge: its requirement record alone names it. Give
                        // that type node the division's source anchor before
                        // emission.
                        self.record(
                            key.clone(),
                            OccurrenceRole::Generated,
                            node.location().clone(),
                        )?;
                    }
                }
            }
            self.lowering_type_ref(node)?
        };
        self.captured_typed_application(
            node.location(),
            result_type,
            operator,
            operation,
            arguments,
            children,
        )
    }

    /// The result type of `argument` when it directly names an application
    /// of `filament.op.numeric.narrow`.
    #[ix_trace_rs::string_edge]
    fn narrow_application_result_type(&self, argument: &MemberTerm) -> Option<NodeKey> {
        let MemberTerm::Leaf(leaf) = argument else {
            return None;
        };
        let reference = leaf.reference_target()?;
        let body = match reference {
            NodeRef::Admitted(key) => self.graph.node(key.clone()).map(SemanticNode::body),
            NodeRef::Pending(handle) => self.drafts.get(handle).map(|draft| &draft.content.body),
        }?;
        let application = body.application_term()?;
        if application.operation.identity != "filament.op.numeric.narrow" {
            return None;
        }
        let result_type = application.result_type.admitted()?.clone();
        Some(result_type)
    }

    /// Key an application node typed at `result_type`, denoted by the
    /// region `location`, and return a reference to it.
    fn typed_application(
        &mut self,
        location: &Location,
        result_type: impl Into<NodeRef>,
        operator: Operator,
        operation: Operation,
        arguments: Vec<MemberTerm>,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        self.typed_application_selected(
            location,
            result_type.into(),
            operator,
            operation,
            arguments,
        )
        .map(|(term, _)| term)
    }

    #[implements("FR-531-AC-65")]
    fn captured_typed_application(
        &mut self,
        location: &Location,
        result_type: impl Into<NodeRef>,
        operator: Operator,
        operation: Operation,
        arguments: Vec<MemberTerm>,
        children: Vec<usize>,
    ) -> Result<CapturedLeaf, SemanticCheckRefusal> {
        let bearing = !matches!(
            operator,
            Operator::Let | Operator::Conditional | Operator::Case
        );
        let (term, selected) = self.typed_application_selected(
            location,
            result_type.into(),
            operator,
            operation,
            arguments,
        )?;
        let edge =
            self.captured_edge(bearing.then_some(selected), children, Vec::new(), location)?;
        Ok(CapturedLeaf {
            term,
            edge: Some(edge),
        })
    }

    #[implements("FR-531-AC-65")]
    fn typed_application_selected(
        &mut self,
        location: &Location,
        result_type: NodeRef,
        operator: Operator,
        operation: Operation,
        arguments: Vec<MemberTerm>,
    ) -> Result<(LeafTerm, usize), SemanticCheckRefusal> {
        let key = self.insert_ref(
            location,
            NodeTag::Expression,
            crate::check::node_key::semantic_form(operator),
            Some(result_type.clone()),
            None,
            BodyTerm::application_node(operator, operation, result_type, arguments),
        )?;
        let selected = self.selected_record(key.clone(), OccurrenceRole::Expression, location)?;
        Ok((LeafTerm::reference_node(key), selected))
    }

    /// Key a `value` node for checked `node` and return a reference to it.
    fn value_node(
        &mut self,
        node: CheckedNode<'_>,
        form: &'static str,
        semantic_type: NodeRef,
        body: BodyTerm,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        self.value_node_at(node.location(), form, semantic_type, body)
    }

    #[implements("FR-531-AC-65")]
    fn captured_value_node(
        &mut self,
        node: CheckedNode<'_>,
        form: &'static str,
        semantic_type: NodeRef,
        body: BodyTerm,
        children: Vec<usize>,
    ) -> Result<CapturedLeaf, SemanticCheckRefusal> {
        let term = self.value_node(node, form, semantic_type, body)?;
        let follow_children = matches!(
            form,
            "record_value" | "tuple_value" | "option_value" | "map_value"
        );
        let edge = self.captured_edge_with_walk(
            None,
            children,
            Vec::new(),
            follow_children,
            node.location(),
        )?;
        Ok(CapturedLeaf {
            term,
            edge: Some(edge),
        })
    }

    /// Map entries are ordered two-term aggregates, without named bindings.
    #[implements("FR-531-AC-65", "FSpec-FR-322-AC-659")]
    fn captured_map_value_node(
        &mut self,
        node: CheckedNode<'_>,
        semantic_type: NodeRef,
        terms: Vec<CapturedLeaf>,
    ) -> Result<CapturedLeaf, SemanticCheckRefusal> {
        let children = terms.iter().filter_map(|term| term.edge).collect();
        let mut terms = terms.into_iter();
        let mut entries = Vec::new();
        while let Some(key) = terms.next() {
            let value = terms
                .next()
                .ok_or_else(|| fault(node.location(), KeyFault::RecordSlotCount))?;
            entries.push(MemberTerm::Group(GroupTerm::new(vec![
                GroupMember::Leaf(key.term),
                GroupMember::Leaf(value.term),
            ])));
        }
        self.captured_value_node(
            node,
            "map_value",
            semantic_type,
            BodyTerm::aggregate(entries),
            children,
        )
    }

    /// Key a `value` node located at `location` and return a reference to it.
    pub(super) fn value_node_at(
        &mut self,
        location: &Location,
        form: &'static str,
        semantic_type: NodeRef,
        body: BodyTerm,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let key = self.insert_ref(
            location,
            NodeTag::Value,
            form,
            Some(semantic_type),
            None,
            body,
        )?;
        self.record(key.clone(), OccurrenceRole::Expression, location.clone())?;
        Ok(LeafTerm::reference_node(key))
    }

    /// The `type_argument` member naming `value_type`'s node.
    fn type_argument(
        &mut self,
        value_type: &ValueType,
        location: &Location,
    ) -> Result<Member, SemanticCheckRefusal> {
        Ok(Member::TypeArgument {
            declaration: self.type_node(value_type, location)?,
            alias: None,
        })
    }

    /// The `type_argument` member of `node`'s result type, carrying the alias
    /// its source wrote for the argument (FSpec FR-322 "Named type
    /// arguments").
    fn aliased_type_argument(
        &mut self,
        node: CheckedNode<'_>,
    ) -> Result<Member, SemanticCheckRefusal> {
        Ok(Member::TypeArgument {
            declaration: self.type_node(node.value_type(), node.location())?,
            alias: self.scope.facts.type_argument(node),
        })
    }

    /// Lower checked `root` and return the term that names it: a reference
    /// to its node, or to its binder's parameter node for a local read.
    ///
    /// The nodes still to lower and the nodes waiting on their operands are
    /// kept on an explicit heap stack, so a body of any depth lowers in the
    /// same host stack as a flat one. Each frame waits on a node typing
    /// already charged against the node ceiling. Nodes are
    /// built, charged and refused in the order the earlier recursive
    /// lowering reached them -- each node's own type and member nodes before
    /// its operands, its operands in order, then its own node -- so every
    /// key is that lowering's. On a refusal the binders the refused
    /// expression bound are no longer in scope.
    fn expression(
        &mut self,
        root: CheckedNode<'_>,
        binders: &mut Binders<'_>,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        self.captured_expression(root, binders)
            .map(|leaf| leaf.term)
    }

    #[implements("FR-531-AC-65")]
    fn captured_expression(
        &mut self,
        root: CheckedNode<'_>,
        binders: &mut Binders<'_>,
    ) -> Result<CapturedLeaf, SemanticCheckRefusal> {
        if let Some(protocol) = &self.active_protocol {
            let expression_binders = binders
                .scope
                .iter()
                .filter_map(|binder| {
                    Some(filament_checked::construct::checked_protocol_binder_key(
                        binders.slot_names.get(binder.slot)?.clone(),
                        binder.slot,
                        None,
                        binder.parameter.admitted()?.clone(),
                        binder.semantic_type.admitted()?.clone(),
                    ))
                })
                .collect();
            self.protocol_expression_binders
                .entry(protocol.clone())
                .or_default()
                .push(
                    filament_checked::construct::checked_protocol_expression_bindings(
                        root.location().clone(),
                        expression_binders,
                    ),
                );
        }
        let scope = binders.scope.len();
        let lowered = self.lower(root, binders);
        if lowered.is_err() {
            binders.truncate(scope);
        }
        lowered
    }

    /// [`Self::expression`]'s loop: lower a node, or hand a lowered node's
    /// term to the frame waiting for it.
    #[implements("FR-531-AC-65")]
    fn lower(
        &mut self,
        root: CheckedNode<'_>,
        binders: &mut Binders<'_>,
    ) -> Result<CapturedLeaf, SemanticCheckRefusal> {
        let mut frames: Vec<LowerFrame<'_>> = Vec::new();
        let mut step = LowerStep::Descend(root);
        loop {
            step = match step {
                LowerStep::Descend(node) => {
                    frames.push(LowerFrame::Retain(node));
                    self.lower_node(node, binders, &mut frames)?
                }
                LowerStep::Lowered(term) => match frames.pop() {
                    None => return Ok(term),
                    Some(frame) => self.accept_term(frame, term, binders, &mut frames)?,
                },
            };
        }
    }

    /// Start lowering checked `node`: a literal or local read is
    /// lowered now; a node the FR-093 table builds no node for lowers its
    /// operand in its place; any other node builds its own type and member
    /// nodes, pushes its frame and descends into its first operand.
    #[deny(clippy::wildcard_enum_match_arm)]
    #[implements("FR-680-AC-1")]
    #[implements("FR-093-AC-78", "FR-093-AC-79", "FR-531-AC-65", "FSpec-FR-322-AC-659")]
    #[implements("FSpec-FR-828-AC-1", "FSpec-FR-828-AC-9", "FSpec-FR-322-AC-482")]
    fn lower_node<'n>(
        &mut self,
        node: CheckedNode<'n>,
        binders: &Binders<'_>,
        frames: &mut Vec<LowerFrame<'n>>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = match node.kind() {
            NodeKind::Literal(CheckedLiteral(value)) => {
                return self
                    .literal(node, value)
                    .map(CapturedLeaf::atomic)
                    .map(LowerStep::Lowered);
            }
            NodeKind::ReferenceLiteral { identity, .. } => {
                return self
                    .reference_literal(node, identity)
                    .map(CapturedLeaf::atomic)
                    .map(LowerStep::Lowered);
            }
            NodeKind::Local(slot) => return self.lower_local(node, binders, slot),
            // FR-391 "Lowering": the population operand of `allInstances` or
            // `lookup` references the population's `relation`/`population`
            // node (FR-322 "Population references").
            NodeKind::NamedPopulation { population, .. } => {
                let key = self.population_reference_node(population, node.location())?;
                return Ok(LowerStep::Lowered(CapturedLeaf::atomic(
                    LeafTerm::reference_node(key.into()),
                )));
            }
            NodeKind::Coerce(operand, interval) => {
                if !super::ir::coerce_narrows(self.scope, node.at(*operand), interval, self.exact())
                    .map_err(stopped(node.location()))?
                {
                    return Ok(LowerStep::Descend(node.at(*operand)));
                }
                let interval = interval
                    .checked_copy(self.exec.bounds(), self.exec.storage())
                    .map_err(stopped(node.location()))?;
                let member = self.type_argument(&ValueType::Int(interval), node.location())?;
                (
                    Keyed::Application(
                        Operator::Convert,
                        Operation {
                            member: Some(member),
                            ..plain("filament.op.numeric.narrow")
                        },
                    ),
                    Operands::One(operand),
                )
            }
            NodeKind::Let {
                slot, value, body, ..
            } => {
                frames.push(LowerFrame::Let(Box::new(LetFrame {
                    node,
                    slot: *slot,
                    value: node.at(*value),
                    body: node.at(*body),
                    bound: None,
                })));
                return Ok(LowerStep::Descend(node.at(*value)));
            }
            NodeKind::If {
                condition,
                then,
                otherwise,
            } => (
                Keyed::Application(Operator::Conditional, plain("filament.op.control.if")),
                Operands::Three(condition, then, otherwise),
            ),
            NodeKind::Arithmetic(operator, left, right) => {
                let identity = match operator {
                    Arithmetic::Add => "filament.op.integer.add",
                    Arithmetic::Subtract => "filament.op.integer.sub",
                    Arithmetic::Multiply => "filament.op.integer.mul",
                };
                (
                    Keyed::Application(Operator::Binary, plain(identity)),
                    Operands::Two(left, right),
                )
            }
            NodeKind::IntegerDivision {
                operator,
                left,
                right,
                ..
            } => {
                let (identity, laws) = match operator {
                    IntegerDivisionOperator::Div => (
                        "filament.op.integer.div",
                        vec![self.law(LawRole::IntegerDivision, node.location())?],
                    ),
                    IntegerDivisionOperator::Rem => (
                        "filament.op.integer.rem",
                        vec![self.law(LawRole::IntegerDivision, node.location())?],
                    ),
                    IntegerDivisionOperator::Mod => ("filament.op.integer.mod", Vec::new()),
                };
                (
                    Keyed::Application(
                        Operator::Binary,
                        Operation {
                            laws,
                            ..plain(identity)
                        },
                    ),
                    Operands::Two(left, right),
                )
            }
            NodeKind::Negate(operand) => match node.at(*operand).value_type() {
                ValueType::Float(float) => {
                    let width = match float.width() {
                        filament_exact::IeeeWidth::Binary32 => "float32",
                        filament_exact::IeeeWidth::Binary64 => "float64",
                    };
                    let law = self.law(LawRole::IeeeProfile, node.location())?;
                    let identity = format!("filament.op.ieee.{width}.negate");
                    (
                        Keyed::Application(
                            Operator::Unary,
                            Operation {
                                laws: vec![law],
                                ..plain(&identity)
                            },
                        ),
                        Operands::One(operand),
                    )
                }
                ValueType::Boolean
                | ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_)
                | ValueType::Quantity(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::Text(_)
                | ValueType::String
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Bytes
                | ValueType::JsonObject
                | ValueType::Enum(_)
                | ValueType::Option(_)
                | ValueType::Composite(_)
                | ValueType::Collection(_)
                | ValueType::Map(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::Reference(_)
                | ValueType::ClockReference
                | ValueType::Population(_) => (
                    Keyed::Application(Operator::Unary, plain("filament.op.integer.negate")),
                    Operands::One(operand),
                ),
            },
            NodeKind::Divide { left, right, .. } => (
                Keyed::Application(Operator::Binary, plain("filament.op.rational.div")),
                Operands::Two(left, right),
            ),
            NodeKind::Rational {
                operator,
                left,
                right,
                ..
            } => {
                let identity = format!("filament.op.rational.{}", arithmetic_suffix(*operator));
                (
                    Keyed::Application(Operator::Binary, plain(&identity)),
                    Operands::Two(left, right),
                )
            }
            NodeKind::RationalNegate(operand, _) => (
                Keyed::Application(Operator::Unary, plain("filament.op.rational.negate")),
                Operands::One(operand),
            ),
            NodeKind::Decimal {
                operator,
                left,
                right,
                target,
            } => {
                let identity = format!("filament.op.decimal.{}", arithmetic_suffix(*operator));
                (
                    Keyed::Application(
                        Operator::Binary,
                        Operation {
                            mode: Some(OperationMode::Rounding(target.rounding())),
                            ..plain(&identity)
                        },
                    ),
                    Operands::Two(left, right),
                )
            }
            NodeKind::DecimalNegate(operand, _) => (
                Keyed::Application(Operator::Unary, plain("filament.op.decimal.negate")),
                Operands::One(operand),
            ),
            NodeKind::Quantity(operator, left, right) => {
                let identity = format!("filament.op.quantity.{}", arithmetic_suffix(*operator));
                (
                    Keyed::Application(Operator::Binary, plain(&identity)),
                    Operands::Two(left, right),
                )
            }
            NodeKind::QuantityNegate(operand) => (
                Keyed::Application(Operator::Unary, plain("filament.op.quantity.negate")),
                Operands::One(operand),
            ),
            NodeKind::QuantityPower(base, exponent) => (
                Keyed::Application(Operator::Binary, plain("filament.op.quantity.pow")),
                Operands::Two(base, exponent),
            ),
            NodeKind::QuantityScale { quantity, factor } => (
                Keyed::Application(Operator::Binary, plain("filament.op.quantity.scale")),
                Operands::Two(quantity, factor),
            ),
            NodeKind::QuantityScaleDiv { quantity, factor } => (
                Keyed::Application(Operator::Binary, plain("filament.op.quantity.scale_div")),
                Operands::Two(quantity, factor),
            ),
            NodeKind::TupleProject {
                operand, position, ..
            } => {
                let position = u64::try_from(*position)
                    .map_err(|_| fault(node.location(), KeyFault::UnbuiltLiteral))?;
                let ValueType::Composite(declaration) = node.at(*operand).value_type() else {
                    return Err(fault(node.location(), KeyFault::UnbuiltLiteral));
                };
                (
                    Keyed::Application(
                        Operator::Query,
                        Operation {
                            member: Some(Member::Position {
                                declaration: declaration.clone(),
                                position,
                            }),
                            ..plain("filament.op.tuple.project")
                        },
                    ),
                    Operands::One(operand),
                )
            }
            NodeKind::StepIdentityProject { operand, member } => (
                Keyed::Application(
                    Operator::Query,
                    Operation {
                        member: Some(Member::StepIdentityComponent {
                            name: identifier(
                                match member {
                                    filament_checked::node::StepIdentityMember::Index => "index",
                                    filament_checked::node::StepIdentityMember::Message => {
                                        "message"
                                    }
                                },
                                node.location(),
                                self.exact(),
                            )?,
                        }),
                        ..plain("filament.op.step_identity.project")
                    },
                ),
                Operands::One(operand),
            ),
            NodeKind::Index {
                collection, index, ..
            } => (
                Keyed::Application(
                    Operator::Query,
                    Operation {
                        member: Some(Member::Element {
                            declaration: self
                                .type_node(node.at(*collection).value_type(), node.location())?,
                        }),
                        ..plain("filament.op.collection.index")
                    },
                ),
                Operands::Two(collection, index),
            ),
            NodeKind::Ieee(operator, rounding, left, right) => {
                let ValueType::Float(float) = node.at(*left).value_type() else {
                    return Err(fault(node.location(), KeyFault::UntypedIeeeOperand));
                };
                let width = match float.width() {
                    filament_exact::IeeeWidth::Binary32 => "float32",
                    filament_exact::IeeeWidth::Binary64 => "float64",
                };
                let law = self.law(LawRole::IeeeProfile, node.location())?;
                let identity = format!("filament.op.ieee.{width}.{}", arithmetic_suffix(*operator));
                (
                    Keyed::Application(
                        Operator::Binary,
                        Operation {
                            laws: vec![law],
                            mode: Some(OperationMode::Rounding(*rounding)),
                            ..plain(&identity)
                        },
                    ),
                    Operands::Two(left, right),
                )
            }
            NodeKind::IeeeSquareRoot(rounding, operand) => {
                let ValueType::Float(float) = node.at(*operand).value_type() else {
                    return Err(fault(node.location(), KeyFault::UntypedIeeeOperand));
                };
                let width = match float.width() {
                    filament_exact::IeeeWidth::Binary32 => "float32",
                    filament_exact::IeeeWidth::Binary64 => "float64",
                };
                let law = self.law(LawRole::IeeeProfile, node.location())?;
                let identity = format!("filament.op.ieee.{width}.sqrt");
                (
                    Keyed::Application(
                        Operator::Call,
                        Operation {
                            laws: vec![law],
                            mode: Some(OperationMode::Rounding(*rounding)),
                            ..plain(&identity)
                        },
                    ),
                    Operands::One(operand),
                )
            }
            NodeKind::IeeeFloat32Fma(rounding, a, b, c)
            | NodeKind::IeeeFloat64Fma(rounding, a, b, c) => {
                let width = if matches!(node.kind(), NodeKind::IeeeFloat32Fma(..)) {
                    "float32"
                } else {
                    "float64"
                };
                let law = self.law(LawRole::IeeeProfile, node.location())?;
                let identity = format!("filament.op.ieee.{width}.fma");
                (
                    Keyed::Application(
                        Operator::Call,
                        Operation {
                            laws: vec![law],
                            mode: Some(OperationMode::Rounding(*rounding)),
                            ..plain(&identity)
                        },
                    ),
                    Operands::Three(a, b, c),
                )
            }
            NodeKind::IeeeTotalOrder(_, left, right) => (
                Keyed::Application(
                    Operator::Call,
                    Operation {
                        laws: vec![self.law(LawRole::IeeeProfile, node.location())?],
                        ..plain("filament.op.ieee.total_order")
                    },
                ),
                Operands::Two(left, right),
            ),
            NodeKind::IeeeBitIdentical(left, right) => (
                Keyed::Application(
                    Operator::Call,
                    Operation {
                        laws: vec![self.law(LawRole::IeeeProfile, node.location())?],
                        ..plain("filament.op.ieee.bit_identical")
                    },
                ),
                Operands::Two(left, right),
            ),
            NodeKind::ConvertText(target, operand) => {
                return self.lower_convert_text(node, frames, target, operand)
            }
            NodeKind::ConvertDecimal(operand, target) => {
                return self.lower_convert_decimal(node, frames, operand, target)
            }
            NodeKind::Order(operator, kind, left, right) => {
                let family = match kind {
                    OrderedKind::Integers => "integer",
                    OrderedKind::Rationals => "rational",
                    OrderedKind::Decimals => "decimal",
                    OrderedKind::Enums => "enum",
                    OrderedKind::Texts => "text",
                    OrderedKind::Quantities => "quantity",
                    // The checker lowers a float ordering to
                    // `IeeeTotalOrder` compositions, never to `Order`.
                    OrderedKind::Float => {
                        return Err(fault(node.location(), KeyFault::UntypedIeeeOperand));
                    }
                };
                let mut operation = plain(&format!(
                    "filament.op.{family}.{}",
                    ordering_suffix(*operator)
                ));
                if let OrderedKind::Texts = kind {
                    operation.laws = vec![self.law(LawRole::TextProfile, node.location())?];
                    operation.mode =
                        text_profile(node.at(*left).value_type()).map(OperationMode::TextProfile);
                }
                (
                    Keyed::Application(Operator::Binary, operation),
                    Operands::Two(left, right),
                )
            }
            NodeKind::Equality(operator, _, left, right) => {
                let suffix = match operator {
                    EqualityOperator::Equal => "eq",
                    EqualityOperator::NotEqual => "ne",
                };
                let operation =
                    self.equality(node.at(*left).value_type(), suffix, node.location())?;
                (
                    Keyed::Application(Operator::Binary, operation),
                    Operands::Two(left, right),
                )
            }
            NodeKind::IeeeNumericEquality(left, right) => (
                Keyed::Application(
                    Operator::Call,
                    Operation {
                        laws: vec![self.law(LawRole::IeeeProfile, node.location())?],
                        ..plain("filament.op.ieee.numeric_equal")
                    },
                ),
                Operands::Two(left, right),
            ),
            NodeKind::Connective(connective, _, left, right) => {
                let identity = match connective {
                    Connective::And => "filament.op.boolean.and",
                    Connective::Or => "filament.op.boolean.or",
                    Connective::Implies => "filament.op.boolean.implies",
                };
                (
                    Keyed::Application(Operator::Binary, plain(identity)),
                    Operands::Two(left, right),
                )
            }
            NodeKind::Not(operand) => (
                Keyed::Application(Operator::Unary, plain("filament.op.boolean.not")),
                Operands::One(operand),
            ),
            NodeKind::Field { operand, field, .. } => {
                return self.lower_field(node, frames, operand, field)
            }
            NodeKind::Attribute {
                reference,
                field,
                derefed,
                ..
            } => {
                // FR-093/FR-094 (QC-24): `filament.op.model.deref` over the
                // reference, typed at its object type `T`'s model node, and
                // over it the `record.project` of field `name` of `T`.
                let object =
                    self.referenced_object(node.at(*reference).value_type(), node.location())?;
                frames.push(LowerFrame::Attribute {
                    node,
                    object,
                    name: &field.name,
                    explicit_deref: *derefed,
                });
                return Ok(LowerStep::Descend(node.at(*reference)));
            }
            NodeKind::Navigate {
                reference,
                relationship,
                role,
                near,
                ..
            } => return self.lower_navigate(node, frames, reference, relationship, role, near),
            // FR-230 "Presence is derived", FSpec FR-322 "Presence":
            // `present(r.f)` of a clock place is the `presence_read`
            // application over the place's `clock_place` template and the
            // owner term `r`.
            NodeKind::PlacePresence {
                reference,
                field,
                case,
            } => {
                let place = self
                    .timed_place_presence(field.owner.clone(), &field.name, case.as_deref())
                    .ok_or_else(|| {
                        refuse(
                            node.location(),
                            CheckCause::UnsupportedFeature {
                                loci: vec![node.location().clone()],
                            },
                        )
                    })?;
                return self.next_operand(
                    Box::new(OperandsFrame {
                        node,
                        operands: Operands::One(reference),
                        next: 0,
                        terms: vec![CapturedLeaf::atomic(LeafTerm::reference_node(place.into()))],
                        keyed: Keyed::Application(
                            Operator::Present,
                            plain("filament.op.option.present"),
                        ),
                    }),
                    frames,
                );
            }
            NodeKind::PlaceReference {
                reference,
                place,
                slots,
            } => {
                // A collection-typed read is the slot domain of the place (FSpec FR-772).
                let keyed = if matches!(node.value_type(), ValueType::Collection(_)) {
                    Keyed::Application(Operator::Slots, plain("filament.op.option.slots"))
                } else {
                    Keyed::Application(Operator::PlaceRef, plain("filament.op.clock_reference.ref"))
                };
                return self.next_operand(
                    Box::new(OperandsFrame {
                        node,
                        operands: Operands::FirstThenEach(reference, slots),
                        next: 0,
                        terms: vec![CapturedLeaf::atomic(LeafTerm::reference_node(
                            place.clone().into(),
                        ))],
                        keyed,
                    }),
                    frames,
                );
            }
            // These checked forms have no S4 representation yet.
            NodeKind::PopulationObjects { population } => {
                let population = self.population_reference_node(population, node.location())?;
                let result_type = self.type_ref(node.value_type(), node.location())?;
                let operation = self.all_instances_operation(node.value_type(), node.location())?;
                let term = self.captured_typed_application(
                    node.location(),
                    result_type,
                    Operator::Query,
                    operation,
                    vec![MemberTerm::Leaf(LeafTerm::reference_node(
                        population.into(),
                    ))],
                    Vec::new(),
                )?;
                return Ok(LowerStep::Lowered(term));
            }
            NodeKind::SlotPresence {
                reference,
                field,
                all,
            } => {
                let owner = node.at(*reference);
                let field = field.name.clone();
                let all = *all;
                frames.push(LowerFrame::SlotPresence { node, field, all });
                return Ok(LowerStep::Descend(owner));
            }
            NodeKind::History {
                reference,
                object_type,
                field,
            } => {
                // FSpec FR-322 "Refinement row expressions": a history read
                // is `filament.op.refinement.history` over the receiver,
                // naming the field by the model node of the concrete type
                // the refinement adds it to. The refinement does not enter
                // the node's key.
                let declaration = self.object_node(object_type.clone(), node.location())?;
                let name = binding_name(field, node.location(), self.exact())?;
                (
                    Keyed::Application(
                        Operator::Query,
                        Operation {
                            member: Some(Member::History { declaration, name }),
                            ..plain("filament.op.refinement.history")
                        },
                    ),
                    Operands::One(reference),
                )
            }
            NodeKind::Present(operand) => (
                Keyed::Application(Operator::Present, plain("filament.op.option.present")),
                Operands::One(operand),
            ),
            NodeKind::Value(operand) => (
                Keyed::Application(Operator::Value, plain("filament.op.option.value")),
                Operands::One(operand),
            ),
            NodeKind::OptionSome(operand) => {
                let semantic_type = self.value_type_node(node, binders)?;
                (Keyed::OptionValue(semantic_type), Operands::One(operand))
            }
            NodeKind::Call {
                function,
                arguments,
            } => {
                let callee = match self.functions.get(*function).cloned().flatten() {
                    Some(callee) => callee,
                    None => {
                        if self.functions.get(*function).is_none() {
                            return Err(fault(node.location(), KeyFault::UnresolvedDraft));
                        }
                        let placeholder = self.placeholder();
                        self.functions[*function] = Some(placeholder.clone());
                        self.unsettled_functions.push(*function);
                        self.functions_open = true;
                        placeholder
                    }
                };
                let mut terms = Vec::with_capacity(arguments.len() + 1);
                terms.push(CapturedLeaf::atomic(LeafTerm::reference_node(callee)));
                return self.next_operand(
                    Box::new(OperandsFrame {
                        node,
                        operands: Operands::Each(arguments),
                        next: 0,
                        terms,
                        keyed: Keyed::Application(
                            Operator::Call,
                            plain("filament.op.function.call"),
                        ),
                    }),
                    frames,
                );
            }
            // ADR-015 D-5: an imported call is a `filament.op.function.call`
            // application whose callee is the `dependency_reference` term.
            NodeKind::ImportedCall {
                callee, arguments, ..
            } => {
                let mut terms = Vec::with_capacity(arguments.len() + 1);
                terms.push(CapturedLeaf::atomic(LeafTerm::DependencyReference {
                    node: NodeRef::Admitted(callee.clone()),
                }));
                return self.next_operand(
                    Box::new(OperandsFrame {
                        node,
                        operands: Operands::Each(arguments),
                        next: 0,
                        terms,
                        keyed: Keyed::Application(
                            Operator::Call,
                            plain("filament.op.function.call"),
                        ),
                    }),
                    frames,
                );
            }
            NodeKind::Tuple {
                declaration,
                arguments,
            } => {
                let semantic_type =
                    self.composite_type_node(declaration.clone(), node.location())?;
                (
                    Keyed::Value("tuple_value", semantic_type),
                    Operands::Each(arguments),
                )
            }
            NodeKind::Record { declaration, slots } => {
                return self.lower_record(node, frames, declaration, slots)
            }
            NodeKind::Collection {
                collection_type,
                elements,
            } => {
                let identity = format!(
                    "filament.op.collection.{}",
                    collection_form(collection_type.kind())
                );
                let leaves =
                    self.leaves(LeafSource::ResultInner(node.value_type()), node.location())?;
                (
                    Keyed::Application(
                        Operator::Collection,
                        Operation {
                            leaves,
                            ..plain(&identity)
                        },
                    ),
                    Operands::Each(elements),
                )
            }
            NodeKind::Map { map_type, entries } => {
                let key = self.map_key_node(map_type.key(), node.location())?;
                let value = self.build_type_node(map_type.values(), node.location())?;
                let semantic_type = self.map_type(map_type, key, value, node.location())?;
                (Keyed::MapValue(semantic_type), Operands::Map(entries))
            }
            NodeKind::ConvertCollection { target, operand } => {
                let target = target
                    .checked_copy(self.exec.bounds(), self.exec.storage())
                    .and_then(|target| {
                        ValueType::collection(target, self.exec.bounds(), self.exec.storage())
                    })
                    .map_err(stopped(node.location()))?;
                let member = self.type_argument(&target, node.location())?;
                let leaves =
                    self.leaves(LeafSource::ResultInner(node.value_type()), node.location())?;
                (
                    Keyed::Application(
                        Operator::Convert,
                        Operation {
                            member: Some(member),
                            leaves,
                            ..plain("filament.op.collection.convert")
                        },
                    ),
                    Operands::One(operand),
                )
            }
            NodeKind::ConvertScalar(target, operand) => {
                return self.lower_convert_scalar(node, frames, target, operand)
            }
            NodeKind::IeeeToRational(operand, domain) => {
                let law = self.law(LawRole::IeeeProfile, node.location())?;
                let domain = domain
                    .checked_copy(self.exec.bounds(), self.exec.storage())
                    .map_err(stopped(node.location()))?;
                let member = self.type_argument(&ValueType::Rational(domain), node.location())?;
                (
                    Keyed::Application(
                        Operator::Convert,
                        Operation {
                            laws: vec![law],
                            member: Some(member),
                            ..plain("filament.op.ieee.to_rational")
                        },
                    ),
                    Operands::One(operand),
                )
            }
            NodeKind::Seq {
                slot,
                low,
                high,
                body,
                ..
            } => {
                frames.push(LowerFrame::Seq(Box::new(SeqFrame {
                    node,
                    slot: *slot,
                    high: node.at(*high),
                    body: node.at(*body),
                    low_term: None,
                    high_term: None,
                    bound: None,
                })));
                return self.seq_bound(node.at(*low));
            }
            NodeKind::Query {
                visit,
                slot,
                source,
                body,
                ..
            } => return self.lower_query(node, frames, visit, slot, source, body),
            NodeKind::Flatten(operand) => return self.lower_flatten(node, frames, operand),
            NodeKind::Fold {
                accumulator,
                binder,
                source,
                step,
                identity,
                ..
            } => {
                frames.push(LowerFrame::Fold(Box::new(FoldFrame {
                    node,
                    accumulator: *accumulator,
                    binder: *binder,
                    source: node.at(*source),
                    step: node.at(*step),
                    identity: identity.map(|identity| node.at(identity)),
                    stage: FoldStage::Source,
                })));
                return Ok(LowerStep::Descend(node.at(*source)));
            }
            NodeKind::Size(operand) => match text_profile(node.at(*operand).value_type()) {
                Some(profile) => (
                    Keyed::Application(
                        Operator::Call,
                        Operation {
                            laws: vec![self.law(LawRole::TextProfile, node.location())?],
                            mode: Some(OperationMode::TextProfile(profile)),
                            ..plain("filament.op.text.size")
                        },
                    ),
                    Operands::One(operand),
                ),
                None => {
                    let source = node.at(*operand);
                    if let ValueType::Collection(collection) = source.value_type() {
                        let place = match source.kind() {
                            NodeKind::PlaceReference { place, .. } => Some(place.clone()),
                            NodeKind::Field { operand, field, .. }
                                if matches!(collection.element(), ValueType::ClockReference)
                                    && matches!(
                                        source.at(*operand).value_type(),
                                        ValueType::Reference(_)
                                    ) =>
                            {
                                Some(field.declaration())
                            }
                            NodeKind::Literal(_)
                            | NodeKind::ReferenceLiteral { .. }
                            | NodeKind::Coerce(..)
                            | NodeKind::Local(_)
                            | NodeKind::Let { .. }
                            | NodeKind::If { .. }
                            | NodeKind::Arithmetic(..)
                            | NodeKind::IntegerDivision { .. }
                            | NodeKind::Negate(_)
                            | NodeKind::Divide { .. }
                            | NodeKind::Rational { .. }
                            | NodeKind::RationalNegate(..)
                            | NodeKind::Decimal { .. }
                            | NodeKind::DecimalNegate(..)
                            | NodeKind::Ieee(..)
                            | NodeKind::IeeeSquareRoot(..)
                            | NodeKind::IeeeFloat32Fma(..)
                            | NodeKind::IeeeFloat64Fma(..)
                            | NodeKind::Quantity(..)
                            | NodeKind::QuantityScale { .. }
                            | NodeKind::QuantityScaleDiv { .. }
                            | NodeKind::QuantityNegate(_)
                            | NodeKind::QuantityPower(..)
                            | NodeKind::ConvertDecimal(..)
                            | NodeKind::Order(..)
                            | NodeKind::Equality(..)
                            | NodeKind::IeeeNumericEquality(..)
                            | NodeKind::IeeeTotalOrder(..)
                            | NodeKind::IeeeBitIdentical(..)
                            | NodeKind::Connective(..)
                            | NodeKind::Not(_)
                            | NodeKind::Field { .. }
                            | NodeKind::TupleProject { .. }
                            | NodeKind::Index { .. }
                            | NodeKind::Attribute { .. }
                            | NodeKind::Navigate { .. }
                            | NodeKind::Present(_)
                            | NodeKind::PlacePresence { .. }
                            | NodeKind::SlotPresence { .. }
                            | NodeKind::Value(_)
                            | NodeKind::OptionSome(_)
                            | NodeKind::Call { .. }
                            | NodeKind::ImportedCall { .. }
                            | NodeKind::Tuple { .. }
                            | NodeKind::Record { .. }
                            | NodeKind::Collection { .. }
                            | NodeKind::Map { .. }
                            | NodeKind::ConvertCollection { .. }
                            | NodeKind::ConvertScalar(..)
                            | NodeKind::ConvertText(..)
                            | NodeKind::IeeeToRational(..)
                            | NodeKind::Query { .. }
                            | NodeKind::Flatten(_)
                            | NodeKind::Fold { .. }
                            | NodeKind::Size(_)
                            | NodeKind::Contains(..)
                            | NodeKind::BytesLength(_)
                            | NodeKind::BytesConcat(..)
                            | NodeKind::DropFirst(_)
                            | NodeKind::RemoveOne(..)
                            | NodeKind::AllInstances { .. }
                            | NodeKind::Lookup { .. }
                            | NodeKind::Dispatch { .. }
                            | NodeKind::Pre(_)
                            | NodeKind::Reaches { .. }
                            | NodeKind::ReachesEnd { .. }
                            | NodeKind::ProtocolReference { .. }
                            | NodeKind::StepRead { .. }
                            | NodeKind::StepIdentityProject { .. }
                            | NodeKind::Case { .. }
                            | NodeKind::UnionValue { .. }
                            | NodeKind::PopulationObjects { .. }
                            | NodeKind::NamedPopulation { .. }
                            | NodeKind::History { .. }
                            | NodeKind::Seq { .. } => None,
                        };
                        if let Some(place) = place {
                            self.poll(node.location())?;
                            self.graph.clock_size_places.insert(place);
                        }
                    }
                    let member = self.type_argument(node.value_type(), node.location())?;
                    (
                        Keyed::Application(
                            Operator::Collection,
                            Operation {
                                member: Some(member),
                                ..plain("filament.op.collection.size")
                            },
                        ),
                        Operands::One(operand),
                    )
                }
            },
            NodeKind::BytesLength(operand) => (
                Keyed::Application(Operator::Unary, plain("filament.op.bytes.length")),
                Operands::One(operand),
            ),
            NodeKind::BytesConcat(left, right) => (
                Keyed::Application(Operator::Binary, plain("filament.op.bytes.concat")),
                Operands::Two(left, right),
            ),
            NodeKind::Contains(collection, item) => {
                return self.lower_contains(node, frames, collection, item)
            }
            NodeKind::DropFirst(source) => {
                let ValueType::Collection(collection_type) = node.at(*source).value_type() else {
                    return Err(fault(node.location(), KeyFault::UnorderedFirstOccurrence));
                };
                let identity = match collection_type.kind() {
                    CollectionKind::Sequence => "filament.op.collection.sequence.drop_first",
                    CollectionKind::OrderedSet => "filament.op.collection.ordered_set.drop_first",
                    CollectionKind::Set | CollectionKind::Bag => {
                        return Err(fault(node.location(), KeyFault::UnorderedFirstOccurrence));
                    }
                };
                (
                    Keyed::Application(Operator::Collection, plain(identity)),
                    Operands::One(source),
                )
            }
            NodeKind::RemoveOne(collection, item) => {
                let leaves = if let ValueType::Collection(collection_type) =
                    node.at(*collection).value_type()
                {
                    self.leaves(
                        LeafSource::Compared(collection_type.element()),
                        node.location(),
                    )?
                } else {
                    Vec::new()
                };
                (
                    Keyed::Application(
                        Operator::Collection,
                        Operation {
                            leaves,
                            ..plain("filament.op.collection.remove_one")
                        },
                    ),
                    Operands::Two(collection, item),
                )
            }
            NodeKind::AllInstances { population } => (
                Keyed::Application(
                    Operator::Query,
                    self.all_instances_operation(node.value_type(), node.location())?,
                ),
                Operands::One(population),
            ),
            NodeKind::Lookup {
                population,
                reference,
                absence,
            } => {
                let object = self.referenced_object(node.value_type(), node.location())?;
                (
                    Keyed::Application(
                        Operator::Query,
                        Operation {
                            member: Some(Member::TypeArgument {
                                declaration: object,
                                alias: None,
                            }),
                            mode: Some(OperationMode::Absence(*absence)),
                            ..plain("filament.op.model.lookup")
                        },
                    ),
                    Operands::Two(population, reference),
                )
            }
            NodeKind::Reaches {
                source,
                target,
                edge,
            } => return self.lower_reaches(node, frames, source, target, edge),
            NodeKind::ReachesEnd {
                source,
                target,
                relationship,
                role,
                near,
                population,
            } => {
                return self.lower_reaches_end(
                    node,
                    frames,
                    source,
                    target,
                    relationship,
                    role,
                    near,
                    population,
                )
            }
            NodeKind::Dispatch {
                receiver,
                operation,
                arguments,
                ..
            } => return self.lower_dispatch(node, frames, receiver, operation, arguments),
            // FR-319, FR-320: a construction is a `union_value` node over the
            // union's type node.
            NodeKind::UnionValue {
                declaration,
                member,
                arguments,
            } => {
                let semantic_type =
                    self.composite_type_node(declaration.clone(), node.location())?;
                let member =
                    self.union_member_name(declaration.clone(), *member, node.location())?;
                (
                    Keyed::UnionValue {
                        semantic_type,
                        member: member.to_owned(),
                    },
                    Operands::Each(arguments),
                )
            }
            // FR-319, FR-320: a `case` is an `expression`/`case` node whose
            // arms are in the union's declared member order.
            NodeKind::Case {
                scrutinee,
                declaration,
                arms,
            } => {
                // The union's type node, which the arm binders' types name.
                self.composite_type_node(declaration.clone(), node.location())?;
                frames.push(LowerFrame::Case(Box::new(CaseFrame {
                    node,
                    declaration: declaration.clone(),
                    arms,
                    scrutinee: None,
                    lowered: Vec::with_capacity(arms.len()),
                    open: None,
                })));
                return Ok(LowerStep::Descend(node.at(*scrutinee)));
            }
            NodeKind::Pre(operand) => (
                Keyed::Application(Operator::Pre, plain("filament.op.state.pre")),
                Operands::One(operand),
            ),
            NodeKind::ProtocolReference { protocol } => {
                return self
                    .protocol_reference(node, *protocol)
                    .map(CapturedLeaf::atomic)
                    .map(LowerStep::Lowered);
            }
            NodeKind::StepRead {
                field,
                protocol,
                node: step,
            } => {
                return self
                    .step_read(node, *field, *protocol, step.index())
                    .map(CapturedLeaf::atomic)
                    .map(LowerStep::Lowered);
            }
            // FR-063/S3 seam: no arm for `NodeKind::__SeamProbe`
            // under `--cfg seam_probe` alone -- this match (already
            // `#[deny(clippy::wildcard_enum_match_arm)]`, this function's own
            // attribute above) is deliberately non-exhaustive (`E0004`) in
            // `xtask seam-probe`'s build of `fsl-semantics`, the seam
            // probe's evidence for the FR-093 identity-lowering pass that
            // feeds v2 emission (ADR-012 §5.1 row S3, "v2 emitter"). Do not
            // add a catch-all to make it compile.
            //
            // The arm below exists only in the probe's build of the crates
            // that depend on this one (`--cfg seam_probe --cfg
            // seam_probe_downstream`), the same shape `FamilyKind::
            // catalog_code_prefix`'s own doc explains.
            #[cfg(seam_probe_downstream)]
            NodeKind::__SeamProbe => unreachable!("never constructed outside the probe build"),
        };
        self.next_operands(node, operands, keyed, frames)
    }

    /// Key `node` over its `operands`: push its frame and descend into the
    /// first operand.
    fn next_operands<'n>(
        &mut self,
        node: CheckedNode<'n>,
        operands: Operands<'n>,
        keyed: Keyed,
        frames: &mut Vec<LowerFrame<'n>>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        self.next_operand(
            Box::new(OperandsFrame {
                node,
                operands,
                next: 0,
                terms: Vec::with_capacity(operands.len()),
                keyed,
            }),
            frames,
        )
    }

    fn lower_local<'n>(
        &mut self,
        node: CheckedNode<'n>,
        binders: &Binders<'_>,
        slot: &'n Slot,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (key, binder_type) = binders
            .find(*slot)
            .map(|binder| (binder.parameter.clone(), binder.semantic_type.clone()))
            .ok_or_else(|| {
                refuse(
                    node.location(),
                    CheckCause::NodePreimage(NodeKeyRefusal::EmptyBindingName),
                )
            })?;
        self.record(
            key.clone(),
            OccurrenceRole::Expression,
            node.location().clone(),
        )?;
        if matches!(node.value_type(), ValueType::Reference(_)) {
            let target = self.type_node(node.value_type(), node.location())?;
            if binder_type != NodeRef::from(target.clone()) {
                return self
                    .captured_typed_application(
                        node.location(),
                        target.clone(),
                        Operator::Convert,
                        Operation {
                            member: Some(Member::TypeArgument {
                                declaration: target,
                                alias: None,
                            }),
                            ..plain("filament.op.reference.upcast")
                        },
                        vec![MemberTerm::reference_node(key)],
                        Vec::new(),
                    )
                    .map(LowerStep::Lowered);
            }
        }
        Ok(LowerStep::Lowered(CapturedLeaf::atomic(
            LeafTerm::reference_node(key),
        )))
    }

    fn lower_convert_text<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        target: &'n ValueType,
        operand: &'n NodeId,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            let target_kind = match target {
                ValueType::Integer | ValueType::Int(_) => "integer",
                ValueType::Decimal(_) => "decimal",
                ValueType::Rational(_) => "rational",
                ValueType::Float(float) => match float.width() {
                    filament_exact::IeeeWidth::Binary32 => "float32",
                    filament_exact::IeeeWidth::Binary64 => "float64",
                },
                ValueType::Quantity(_) => "quantity",
                ValueType::Boolean
                | ValueType::CarriedQuantity(_)
                | ValueType::Text(_)
                | ValueType::String
                | ValueType::Bytes
                | ValueType::JsonObject
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Enum(_)
                | ValueType::Option(_)
                | ValueType::Composite(_)
                | ValueType::Collection(_)
                | ValueType::Map(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::Reference(_)
                | ValueType::ClockReference
                | ValueType::Population(_) => {
                    return Err(refuse(
                        node.location(),
                        CheckCause::IllTyped(filament_exact::IllTypedCause::OperatorIneligible),
                    ));
                }
            };
            let source_family = match node.at(*operand).value_type() {
                ValueType::String => "string",
                ValueType::Text(_) => "text",
                ValueType::Boolean
                | ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_)
                | ValueType::Float(_)
                | ValueType::Quantity(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::Bytes
                | ValueType::JsonObject
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Enum(_)
                | ValueType::Option(_)
                | ValueType::Composite(_)
                | ValueType::Collection(_)
                | ValueType::Map(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::Reference(_)
                | ValueType::ClockReference
                | ValueType::Population(_) => {
                    return Err(refuse(
                        node.location(),
                        CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
                    ));
                }
            };
            let mut laws = Vec::new();
            if matches!(node.at(*operand).value_type(), ValueType::Text(_)) {
                laws.push(self.law(LawRole::TextProfile, node.location())?);
            }
            if matches!(target, ValueType::Float(_)) {
                laws.push(self.law(LawRole::IeeeProfile, node.location())?);
            }
            let mode = match target {
                ValueType::Decimal(decimal) => Some(OperationMode::Rounding(decimal.rounding())),
                ValueType::Float(float) => Some(OperationMode::Rounding(float.rounding())),
                ValueType::Quantity(_) => {
                    Some(OperationMode::Rounding(filament_exact::RoundingMode::Exact))
                }
                ValueType::Boolean
                | ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::Text(_)
                | ValueType::String
                | ValueType::Bytes
                | ValueType::JsonObject
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Enum(_)
                | ValueType::Option(_)
                | ValueType::Composite(_)
                | ValueType::Collection(_)
                | ValueType::Map(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::Reference(_)
                | ValueType::ClockReference
                | ValueType::Population(_) => None,
            };
            let member = self.type_argument(target, node.location())?;
            let identity = format!("filament.op.{source_family}.to_{target_kind}");
            (
                Keyed::Application(
                    Operator::Convert,
                    Operation {
                        laws,
                        mode,
                        member: Some(member),
                        ..plain(&identity)
                    },
                ),
                Operands::One(operand),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    fn lower_convert_decimal<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        operand: &'n NodeId,
        target: &'n DecimalType,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            // FR-149 scale reduction: a decimal of larger maximum scale,
            // or a rational whose denominators exceed 1.
            let reduces = if let ValueType::Decimal(source) = node.at(*operand).value_type() {
                source.max_scale() > target.max_scale()
            } else if let ValueType::Rational(domain) = node.at(*operand).value_type() {
                *domain.denominator().upper() > Integer::one()
            } else {
                false
            };
            let decimal = target
                .checked_copy(self.exec.bounds(), self.exec.storage())
                .map_err(stopped(node.location()))?;
            let member = self.type_argument(&ValueType::Decimal(decimal), node.location())?;
            let operation = if reduces {
                Operation {
                    member: Some(member),
                    mode: Some(OperationMode::Rounding(target.rounding())),
                    ..plain("filament.op.numeric.convert_rounding")
                }
            } else {
                Operation {
                    member: Some(member),
                    ..plain("filament.op.numeric.convert")
                }
            };
            (
                Keyed::Application(Operator::Convert, operation),
                Operands::One(operand),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    fn lower_field<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        operand: &'n NodeId,
        field: &'n RecordField,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            // A clock collection is a place, not a record field: read as a
            // value it is the domain of its live slots.
            if let ValueType::Reference(owner_type) = node.at(*operand).value_type() {
                if self
                    .timed_place_slot(owner_type, field.name(), node.location())?
                    .is_some()
                {
                    let owner = node.at(*operand);
                    frames.push(LowerFrame::SlotDomain {
                        node,
                        field: field.name().to_owned(),
                    });
                    return Ok(LowerStep::Descend(owner));
                }
            }
            let member = self.field_member(field, node.location())?;
            (
                Keyed::Application(
                    Operator::Query,
                    Operation {
                        member: Some(member),
                        ..plain("filament.op.record.project")
                    },
                ),
                Operands::One(operand),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    fn lower_navigate<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        reference: &'n NodeId,
        relationship: &'n DeclarationKey,
        role: &'n str,
        near: &'n EndSide,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            // FR-093/FR-094 (FR-363): one `filament.op.model.navigate` over
            // the reference, naming the end by the relationship's model
            // node and the role. No `deref` node: the reference is the
            // argument.
            let declaration = self.model_node(relationship, node.location())?;
            let destination_type =
                self.destination_type_node(relationship, *near, node.location())?;
            let name = binding_name(role, node.location(), self.exact())?;
            (
                Keyed::Application(
                    Operator::Query,
                    Operation {
                        member: Some(Member::RelationshipEnd {
                            declaration,
                            name,
                            destination_type,
                            population: None,
                        }),
                        ..plain("filament.op.model.navigate")
                    },
                ),
                Operands::One(reference),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    fn lower_record<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        declaration: &'n NodeKey,
        slots: &'n [RecordSlot<NodeId>],
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let semantic_type = self.composite_type_node(declaration.clone(), node.location())?;
        let scope: &'a Scope = self.scope;
        let Some(CompositeShape::Record(declared)) = scope
            .types()
            .composite(declaration, self.exec.bounds(), self.exec.storage())
            .map_err(stopped(node.location()))?
            .map(|c| c.shape())
        else {
            return Err(refuse(
                node.location(),
                CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
            ));
        };
        let fields =
            super::declaration_copy::fields(declared, self.exec.bounds(), self.exec.storage())
                .map_err(stopped(node.location()))?;
        if fields.len() != slots.len() {
            return Err(fault(node.location(), KeyFault::RecordSlotCount));
        }
        let members = Vec::with_capacity(slots.len());
        self.record_members(
            Box::new(RecordFrame {
                node,
                semantic_type,
                fields,
                slots,
                members,
            }),
            frames,
        )
    }

    fn lower_convert_scalar<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        target: &'n EqualityOperand,
        operand: &'n NodeId,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            let Some(target) =
                super::ir::scalar_conversion_target(target, node.at(*operand).value_type())
            else {
                return Ok(LowerStep::Descend(node.at(*operand)));
            };
            let member = self.type_argument(target, node.location())?;
            let operation = if let ValueType::Float(to) = target {
                // FR-397 "Conversion into a float": a float source is a
                // width conversion (`to_float32` rounds under the
                // target's mode, `to_float64` is exact and carries none);
                // an exact source is `from_exact` under the target's mode.
                let law = self.law(LawRole::IeeeProfile, node.location())?;
                let rounding = OperationMode::Rounding(to.rounding());
                let float_source = matches!(node.at(*operand).value_type(), ValueType::Float(_));
                let (identity, mode) = match (float_source, to.width()) {
                    (true, filament_exact::IeeeWidth::Binary32) => {
                        ("filament.op.ieee.to_float32", Some(rounding))
                    }
                    (true, filament_exact::IeeeWidth::Binary64) => {
                        ("filament.op.ieee.to_float64", None)
                    }
                    (
                        false,
                        filament_exact::IeeeWidth::Binary32 | filament_exact::IeeeWidth::Binary64,
                    ) => ("filament.op.ieee.from_exact", Some(rounding)),
                };
                Operation {
                    laws: vec![law],
                    mode,
                    member: Some(member),
                    ..plain(identity)
                }
            } else if matches!(
                node.at(*operand).value_type(),
                ValueType::Quantity(_)
                    | ValueType::BoundedQuantity(_)
                    | ValueType::CarriedQuantity(_)
            ) {
                // FR-093 / FR-497 quantity conversions carry the target
                // carrier's mode, or exact for an uncarried Quantity.
                let rounding = if let ValueType::CarriedQuantity(carried) = &target {
                    carrier_rounding(carried)
                } else {
                    filament_exact::RoundingMode::Exact
                };
                Operation {
                    member: Some(member),
                    mode: Some(OperationMode::Rounding(rounding)),
                    ..plain("filament.op.quantity.convert")
                }
            } else {
                use super::numeric_conversion::{classify, Class};
                let identity = match classify(node.at(*operand).value_type(), target, self.exact())
                    .map_err(stopped(node.location()))?
                {
                    Some(Class::RangeNarrowing) => "filament.op.numeric.narrow",
                    Some(Class::RationalNarrowing) => "filament.op.rational.narrow",
                    Some(Class::Exact) | Some(Class::ScaleReduction) | None => {
                        "filament.op.numeric.convert"
                    }
                };
                Operation {
                    member: Some(member),
                    ..plain(identity)
                }
            };
            (
                Keyed::Application(Operator::Convert, operation),
                Operands::One(operand),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    fn lower_query<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        visit: &'n Visit,
        slot: &'n Slot,
        source: &'n NodeId,
        body: &'n NodeId,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (operator, operation) = match visit {
            Visit::Map => (
                Operator::Collection,
                Operation {
                    leaves: self
                        .leaves(LeafSource::ResultInner(node.value_type()), node.location())?,
                    ..plain("filament.op.collection.map")
                },
            ),
            Visit::Filter => (Operator::Collection, plain("filament.op.collection.filter")),
            Visit::Forall => (Operator::Quantify, plain("filament.op.collection.forall")),
            Visit::Exists => (Operator::Quantify, plain("filament.op.collection.exists")),
            Visit::Count => (
                Operator::Collection,
                Operation {
                    member: Some(self.aliased_type_argument(node)?),
                    ..plain("filament.op.collection.count")
                },
            ),
            Visit::Only => (
                Operator::Collection,
                Operation {
                    member: Some(self.type_argument(node.value_type(), node.location())?),
                    ..plain("filament.op.collection.only")
                },
            ),
            Visit::Sum => {
                let member = Some(self.aliased_type_argument(node)?);
                // FR-093: the identity is the family of `N`; a float
                // sum carries the IEEE profile law and a decimal,
                // float or quantity sum the rounding mode `N` pins
                // (`exact` for a quantity).
                let (identity, laws, mode) = match node.value_type() {
                    ValueType::Rational(_) => ("filament.op.collection.sum.rational", None, None),
                    ValueType::Decimal(total) => (
                        "filament.op.collection.sum.decimal",
                        None,
                        Some(total.rounding()),
                    ),
                    ValueType::Float(total) => (
                        if total.width() == filament_exact::IeeeWidth::Binary32 {
                            "filament.op.collection.sum.float32"
                        } else {
                            "filament.op.collection.sum.float64"
                        },
                        Some(self.law(LawRole::IeeeProfile, node.location())?),
                        Some(total.rounding()),
                    ),
                    ValueType::Quantity(_) => (
                        "filament.op.collection.sum.quantity",
                        None,
                        Some(filament_exact::RoundingMode::Exact),
                    ),
                    // FR-322 "Carried-quantity sum": the mode is the
                    // carrier's, which the summand and result pin.
                    ValueType::CarriedQuantity(carried) => (
                        "filament.op.collection.sum.carried_quantity",
                        None,
                        Some(carrier_rounding(carried)),
                    ),
                    ValueType::Integer | ValueType::Int(_) => {
                        ("filament.op.collection.sum.integer", None, None)
                    }
                    // Typing admits no other total (FR-145).
                    ValueType::Boolean
                    | ValueType::BoundedQuantity(_)
                    | ValueType::Text(_)
                    | ValueType::String
                    | ValueType::Uuid
                    | ValueType::Timestamp
                    | ValueType::Enum(_)
                    | ValueType::Option(_)
                    | ValueType::Composite(_)
                    | ValueType::Collection(_)
                    | ValueType::Map(_)
                    | ValueType::Reference(_)
                    | ValueType::ClockReference
                    | ValueType::Population(_) => {
                        return Err(refuse(
                            node.location(),
                            CheckCause::UnsupportedFeature {
                                loci: vec![node.location().clone()],
                            },
                        ));
                    }
                    ValueType::Bytes | ValueType::JsonObject => {
                        return Err(refuse(
                            node.location(),
                            CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
                        ));
                    }
                };
                (
                    Operator::Collection,
                    Operation {
                        member,
                        laws: laws.into_iter().collect(),
                        mode: mode.map(OperationMode::Rounding),
                        ..plain(identity)
                    },
                )
            }
        };
        frames.push(LowerFrame::Binder(Box::new(BinderFrame {
            node,
            slot: *slot,
            source: node.at(*source),
            body: node.at(*body),
            operator,
            operation,
            bound: None,
        })));
        Ok(LowerStep::Descend(node.at(*source)))
    }

    fn lower_flatten<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        operand: &'n NodeId,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            let leaves =
                self.leaves(LeafSource::ResultInner(node.value_type()), node.location())?;
            if let NodeKind::Query {
                visit: Visit::Map,
                slot,
                source,
                body,
                ..
            } = node.at(*operand).kind()
            {
                // FR-093: `flatMap`, and `flatten(map(..))`, is one
                // `flat_map` node; no node is built for the inner map.
                frames.push(LowerFrame::Binder(Box::new(BinderFrame {
                    node,
                    slot: *slot,
                    source: node.at(*source),
                    body: node.at(*body),
                    operator: Operator::Collection,
                    operation: Operation {
                        leaves,
                        ..plain("filament.op.collection.flat_map")
                    },
                    bound: None,
                })));
                return Ok(LowerStep::Descend(node.at(*source)));
            }
            (
                Keyed::Application(
                    Operator::Collection,
                    Operation {
                        leaves,
                        ..plain("filament.op.collection.flatten")
                    },
                ),
                Operands::One(operand),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    fn lower_contains<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        collection: &'n NodeId,
        item: &'n NodeId,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            let leaves = match node.at(*collection).value_type() {
                ValueType::Collection(collection_type) => self.leaves(
                    LeafSource::Compared(collection_type.element()),
                    node.location(),
                )?,
                // A map is probed by its key type (FSpec FR-144 "Map values").
                ValueType::Map(map_type) => {
                    self.leaves(LeafSource::Compared(map_type.key()), node.location())?
                }
                ValueType::Boolean
                | ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_)
                | ValueType::Float(_)
                | ValueType::Quantity(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::Text(_)
                | ValueType::String
                | ValueType::Bytes
                | ValueType::JsonObject
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Enum(_)
                | ValueType::Option(_)
                | ValueType::Composite(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::Reference(_)
                | ValueType::ClockReference
                | ValueType::Population(_) => Vec::new(),
            };
            (
                Keyed::Application(
                    Operator::Collection,
                    Operation {
                        leaves,
                        ..plain("filament.op.collection.contains")
                    },
                ),
                Operands::Two(collection, item),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    fn lower_reaches<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        source: &'n NodeId,
        target: &'n NodeId,
        edge: &'n FieldRef,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            // FR-105 (pending STD-111's spelling): the edge is named as
            // an attribute read names its field, by the operands'
            // static object type's model node and the field's name.
            let object = self.referenced_object(node.at(*source).value_type(), node.location())?;
            // FR-380 "Field-edge reachability": the population node is
            // over the edge's owner `T`, not the member's `declaration`.
            let population = match self.scope.facts.field_population(node) {
                None => None,
                Some(bound) => {
                    Some(self.bounded_population(&bound, edge.owner.clone(), node.location())?)
                }
            };
            let name = binding_name(&edge.name, node.location(), self.exact())?;
            (
                Keyed::Application(
                    Operator::Reaches,
                    Operation {
                        member: Some(Member::Field {
                            declaration: object,
                            name,
                            explicit_deref: None,
                            population,
                        }),
                        ..plain("filament.op.model.reaches_field")
                    },
                ),
                Operands::Two(source, target),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_reaches_end<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        source: &'n NodeId,
        target: &'n NodeId,
        relationship: &'n DeclarationKey,
        role: &'n str,
        near: &'n EndSide,
        population: &'n Option<AuthoredBound>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            // FR-365/FR-105: one `filament.op.model.reaches` over both
            // references, naming the end by the relationship's model
            // node and the role. No `deref` node: the references are
            // the arguments.
            let declaration = self.model_node(relationship, node.location())?;
            let destination_type =
                self.destination_type_node(relationship, *near, node.location())?;
            let name = binding_name(role, node.location(), self.exact())?;
            // FR-365 "The population link": only a walked population
            // with an authored bound names its node.
            let population = match population {
                None => None,
                Some(bound) => {
                    let near_object = self
                        .scope
                        .relationships()
                        .end_object(relationship, *near)
                        .ok_or_else(|| {
                            refuse(
                                node.location(),
                                CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
                            )
                        })?;
                    Some(self.bounded_population(bound, near_object, node.location())?)
                }
            };
            (
                Keyed::Application(
                    Operator::Reaches,
                    Operation {
                        member: Some(Member::RelationshipEnd {
                            declaration,
                            name,
                            destination_type,
                            population,
                        }),
                        ..plain("filament.op.model.reaches")
                    },
                ),
                Operands::Two(source, target),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    fn lower_dispatch<'n>(
        &mut self,
        node: CheckedNode<'n>,
        frames: &mut Vec<LowerFrame<'n>>,
        receiver: &'n NodeId,
        operation: &'n usize,
        arguments: &'n [NodeId],
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        let (keyed, operands) = {
            // FR-094: the member names the receiver's static object
            // type's model node, whichever supertype declares it.
            let object =
                self.referenced_object(node.at(*receiver).value_type(), node.location())?;
            let member = self
                .scope
                .dispatch_operations
                .get(*operation)
                .map(|operation| operation.member.clone())
                .ok_or_else(|| {
                    refuse(
                        node.location(),
                        CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
                    )
                })?;
            let name = binding_name(&member, node.location(), self.exact())?;
            (
                Keyed::Application(
                    Operator::Call,
                    Operation {
                        member: Some(Member::Operation {
                            declaration: object,
                            name,
                        }),
                        ..plain("filament.op.model.dispatch_call")
                    },
                ),
                Operands::Receiver(receiver, arguments),
            )
        };
        self.next_operands(node, operands, keyed, frames)
    }

    /// Descend into `frame`'s next operand, or key its node once every
    /// operand is lowered.
    #[implements("FR-531-AC-65")]
    #[implements("FSpec-FR-322-AC-659")]
    fn next_operand<'n>(
        &mut self,
        mut frame: Box<OperandsFrame<'n>>,
        frames: &mut Vec<LowerFrame<'n>>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        while let Some(operand) = frame.operands.get(frame.next) {
            frame.next += 1;
            let mut operand = frame.node.at(operand);
            // QSL-2178 retains a selected collection Index beneath a
            // PlaceReference so the definedness walk can prove that the
            // element exists. The emitted place identity still carries the
            // selector itself, not the indexed element value.
            if frame.next > 1 && matches!(frame.node.kind(), NodeKind::PlaceReference { .. }) {
                if let NodeKind::Index { index, .. } = operand.kind() {
                    operand = frame.node.at(*index);
                }
            }
            // FR-358, ADR-013 O-09: an integer literal operand of an FR-357
            // scalar operator or of an integer `eq`/`ne` is a literal term in
            // the application's argument, never a node of its own.
            if let Keyed::Application(_, operation) = &frame.keyed {
                if takes_inline_integer_literals(&operation.identity) {
                    if let NodeKind::Literal(CheckedLiteral(Value::Integer(value))) = operand.kind()
                    {
                        let term = self.copied_integer_literal(value, operand.location())?;
                        frame.terms.push(CapturedLeaf::atomic(term));
                        continue;
                    }
                }
            }
            let node = frame.node;
            if let NodeKind::IeeeNumericEquality(left, right) = node.kind() {
                let other = if frame.next == 1 { right } else { left };
                if let Some(term) = self.member_compared_literal(node, operand, node.at(*other))? {
                    self.retain_checked_node(operand, &term);
                    frame.terms.push(CapturedLeaf::atomic(term));
                    continue;
                }
            }
            frames.push(LowerFrame::Operands(frame));
            return Ok(LowerStep::Descend(operand));
        }
        let OperandsFrame {
            node, terms, keyed, ..
        } = *frame;
        match keyed {
            Keyed::Application(operator, operation) => {
                let equality_producer = self.scope.facts.equality_producer(node);
                let location = node.location();
                let dispatch_operation = match node.kind() {
                    NodeKind::Dispatch { operation, .. } => Some(*operation),
                    _ => None,
                };
                let arguments = terms.into_iter().map(CapturedLeaf::member).collect();
                let term = self.captured_application(node, operator, operation, arguments)?;
                if let Some(data) = equality_producer {
                    let LeafTerm::Reference {
                        target: NodeRef::Admitted(key),
                    } = &term.term
                    else {
                        return Err(fault(location, KeyFault::UnresolvedDraft));
                    };
                    let identity =
                        self.equality_identity(node, key.clone(), location.clone(), &data)?;
                    let data = data_at_lowered_types(self.scope, node, &data, self.exact())
                        .map_err(stopped(location))?;
                    self.equality_producer_data
                        .insert((key.clone(), location.clone()), data);
                    self.equality_producer_identities
                        .insert((key.clone(), location.clone()), identity);
                }
                if let Some(operation_index) = dispatch_operation {
                    let LeafTerm::Reference {
                        target: NodeRef::Admitted(application),
                    } = &term.term
                    else {
                        return Err(fault(location, KeyFault::UnresolvedDraft));
                    };
                    let selected = self
                        .scope
                        .dispatch_operations()
                        .get(operation_index)
                        .ok_or_else(|| {
                            fault(
                                location,
                                KeyFault::DispatchOperationOutOfRange {
                                    index: operation_index,
                                },
                            )
                        })?
                        .checked_copy(self.exact().bounds(), self.exact().storage())
                        .map_err(stopped(location))?;
                    let table = self
                        .dispatch_tables
                        .get(selected.table)
                        .cloned()
                        .ok_or_else(|| {
                            fault(
                                location,
                                KeyFault::DispatchTableOutOfRange {
                                    index: selected.table,
                                },
                            )
                        })?;
                    let declaring_node =
                        self.object_node(selected.selected_operation_owner.clone(), location)?;
                    let context_node =
                        self.object_node(selected.receiver_type.clone(), location)?;
                    self.dispatch_producer_decisions.insert(
                        (application.clone(), location.clone()),
                        DispatchProducerDecision {
                            operation: selected,
                            table,
                            declaring_node,
                            context_node,
                        },
                    );
                }
                Ok(term)
            }
            Keyed::Value(form, semantic_type) => {
                let children = terms.iter().filter_map(|term| term.edge).collect();
                self.captured_value_node(
                    node,
                    form,
                    semantic_type,
                    BodyTerm::aggregate(
                        terms
                            .into_iter()
                            .map(|term| MemberTerm::Leaf(term.term))
                            .collect(),
                    ),
                    children,
                )
            }
            Keyed::MapValue(semantic_type) => {
                self.captured_map_value_node(node, semantic_type, terms)
            }
            Keyed::UnionValue {
                semantic_type,
                member,
            } => {
                let children = terms.iter().filter_map(|term| term.edge).collect();
                let payload = GroupTerm::new(
                    terms
                        .into_iter()
                        .map(|term| GroupMember::Leaf(term.term))
                        .collect(),
                );
                self.captured_value_node(
                    node,
                    "union_value",
                    semantic_type,
                    BodyTerm::aggregate(vec![MemberTerm::binding(
                        member,
                        BindingValue::Group(payload),
                    )]),
                    children,
                )
            }
            Keyed::OptionValue(semantic_type) => {
                let child = terms
                    .into_iter()
                    .next()
                    .ok_or_else(|| fault(node.location(), KeyFault::RecordSlotCount))?;
                self.captured_value_node(
                    node,
                    "option_value",
                    semantic_type,
                    BodyTerm::aggregate(vec![MemberTerm::binding(
                        "value",
                        BindingValue::Leaf(child.term),
                    )]),
                    child.edge.into_iter().collect(),
                )
            }
        }
        .map(LowerStep::Lowered)
    }

    #[implements("FR-495-AC-24", "FR-495-AC-26")]
    fn equality_identity(
        &mut self,
        node: CheckedNode<'_>,
        application: NodeKey,
        location: Location,
        data: &EqualityProducerData,
    ) -> Result<super::ir::EqualityProducerIdentity, SemanticCheckRefusal> {
        let unit_ids: Vec<_> = data.units().ids().collect();
        let operand_type_nodes = data
            .operand_type_facts()
            .iter()
            .map(|fact| {
                // An operand that lowers at `Integer` (an integer division,
                // or a control node over one) is compared at that node's type
                // as emitted, never at its checked interval (FR-495-AC-24).
                let lowered = (fact.role == super::ir::EqualityUnitOperandRole::Source)
                    .then(|| node.children().into_iter().nth(fact.operand_position))
                    .flatten()
                    .filter(|child| child.value_type() == &fact.value_type)
                    .map(|child| self.scope.facts.lowered_value_type(child));
                self.type_node(lowered.unwrap_or(&fact.value_type), &location)
                    .map(|node| super::ir::EqualityOperandTypeIdentity {
                        operand_position: fact.operand_position,
                        role: fact.role,
                        node,
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut unit_facts = Vec::with_capacity(data.unit_type_facts().len());
        for operand_fact in data.unit_type_facts() {
            let unit_id = &operand_fact.unit_id;
            let structural_node = self.type_node(&operand_fact.value_type, &location)?;
            let Some(unit) = self.units.get(unit_id.clone()) else {
                return Err(fault(&location, KeyFault::UnheldUnit(unit_id.clone())));
            };
            let mut facts = super::ir::EqualityUnitIdentityFact {
                unit_id: unit_id.clone(),
                structural_node,
                operand_position: operand_fact.operand_position,
                operand_role: operand_fact.role,
                dimensions: Vec::new(),
                dimension_terms: Vec::new(),
                conversion_edges: Vec::new(),
            };
            match unit {
                filament_semantic_value::quantity::QuantityUnit::Declared(unit) => {
                    let mut pending = vec![(
                        unit.dimension_node(),
                        super::ir::EqualityDimensionRole::UnitDimension,
                    )];
                    let mut visited = BTreeSet::new();
                    while let Some((key, role)) = pending.pop() {
                        if !visited.insert((key.clone(), role)) {
                            continue;
                        }
                        let Some(nominal) = self.units.nominal_node(&key) else {
                            return Err(fault(&location, KeyFault::UnheldNominal(key)));
                        };
                        let filament_semantic_value::unit::NominalUnitForm::Dimension {
                            terms, ..
                        } = &nominal.form
                        else {
                            return Err(fault(&location, KeyFault::UnheldNominal(key)));
                        };
                        facts.dimensions.push(super::ir::EqualityDimensionIdentity {
                            unit_id: unit_id.clone(),
                            node: key.clone(),
                            role,
                            ordinal: facts.dimensions.len(),
                        });
                        for (ordinal, (base, exponent)) in terms.iter().enumerate() {
                            facts
                                .dimension_terms
                                .push(super::ir::EqualityDimensionTermIdentity {
                                    unit_id: unit_id.clone(),
                                    declaration: key.clone(),
                                    ordinal,
                                    base: base.clone(),
                                    exponent: self
                                        .exact()
                                        .copy(exponent)
                                        .map_err(stopped(&location))?,
                                });
                            pending.push((
                                base.clone(),
                                super::ir::EqualityDimensionRole::BaseDimension,
                            ));
                        }
                    }

                    let mut current = unit.key();
                    let mut visited_edges = BTreeSet::new();
                    let mut ordinal = 0;
                    loop {
                        if !visited_edges.insert(current.clone()) {
                            return Err(fault(&location, KeyFault::UnheldNominal(current)));
                        }
                        let Some(nominal) = self.units.nominal_node(&current) else {
                            return Err(fault(&location, KeyFault::UnheldNominal(current)));
                        };
                        let filament_semantic_value::unit::NominalUnitForm::Unit { target, .. } =
                            &nominal.form
                        else {
                            return Err(fault(&location, KeyFault::UnheldNominal(current)));
                        };
                        let Some(target) = target else { break };
                        facts
                            .conversion_edges
                            .push(super::ir::EqualityConversionEdgeIdentity {
                                unit_id: unit_id.clone(),
                                source: current,
                                ordinal,
                                target: target.clone(),
                            });
                        current = target.clone();
                        ordinal += 1;
                    }
                    for edge in &facts.conversion_edges {
                        let Some(target_nominal) = self.units.nominal_node(&edge.target) else {
                            return Err(fault(
                                &location,
                                KeyFault::UnheldNominal(edge.target.clone()),
                            ));
                        };
                        let filament_semantic_value::unit::NominalUnitForm::Unit {
                            dimension, ..
                        } = &target_nominal.form
                        else {
                            return Err(fault(
                                &location,
                                KeyFault::UnheldNominal(edge.target.clone()),
                            ));
                        };
                        pending.push((
                            dimension.clone(),
                            super::ir::EqualityDimensionRole::ConversionDimension,
                        ));
                    }
                    while let Some((key, role)) = pending.pop() {
                        if !visited.insert((key.clone(), role)) {
                            continue;
                        }
                        let Some(nominal) = self.units.nominal_node(&key) else {
                            return Err(fault(&location, KeyFault::UnheldNominal(key)));
                        };
                        let filament_semantic_value::unit::NominalUnitForm::Dimension {
                            terms, ..
                        } = &nominal.form
                        else {
                            return Err(fault(&location, KeyFault::UnheldNominal(key)));
                        };
                        facts.dimensions.push(super::ir::EqualityDimensionIdentity {
                            unit_id: unit_id.clone(),
                            node: key.clone(),
                            role,
                            ordinal: facts.dimensions.len(),
                        });
                        for (ordinal, (base, exponent)) in terms.iter().enumerate() {
                            facts
                                .dimension_terms
                                .push(super::ir::EqualityDimensionTermIdentity {
                                    unit_id: unit_id.clone(),
                                    declaration: key.clone(),
                                    ordinal,
                                    base: base.clone(),
                                    exponent: self
                                        .exact()
                                        .copy(exponent)
                                        .map_err(stopped(&location))?,
                                });
                            pending.push((
                                base.clone(),
                                super::ir::EqualityDimensionRole::BaseDimension,
                            ));
                        }
                    }
                }
                filament_semantic_value::quantity::QuantityUnit::Compound(compound) => {
                    for (ordinal, (dimension, _)) in compound.dimension().exponents().enumerate() {
                        facts.dimensions.push(super::ir::EqualityDimensionIdentity {
                            unit_id: unit_id.clone(),
                            node: dimension,
                            role: super::ir::EqualityDimensionRole::CompoundBase,
                            ordinal,
                        });
                    }
                }
            }
            unit_facts.push(facts);
        }

        let text_plan_type_nodes = if matches!(
            data.schedule(),
            filament_semantic_value::declaration::EqualitySchedule::Text
                | filament_semantic_value::declaration::EqualitySchedule::Plan
        ) {
            node.children()
                .into_iter()
                .enumerate()
                .map(|(position, child)| {
                    self.type_node(self.scope.facts.lowered_value_type(child), &location)
                        .map(|key| (position, key))
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            Vec::new()
        };
        let mut enum_member_facts = Vec::new();
        let mut enum_members_seen = HashSet::new();
        if data.schedule() == filament_semantic_value::declaration::EqualitySchedule::Enum {
            for child in node.children() {
                let ValueType::Enum(shape) = child.value_type() else {
                    continue;
                };
                for (position, variant) in shape.variants().enumerate() {
                    let original_identity = variant_type_identity(variant.owner());
                    let (source_declaration, declaration, member_key, case, ordinal, ordered) =
                        if let Some(original_identity) = original_identity {
                            let declarations = self
                                .graph
                                .selected_model_enum_declarations()
                                .filter(|(_, declaration)| {
                                    declaration.selected_document.as_ref()
                                        == variant.owner().package()
                                        && declaration.original_identity.as_ref()
                                            == original_identity
                                })
                                .collect::<Vec<_>>();
                            if declarations.len() != 1 {
                                return Err(fault(
                                    &location,
                                    KeyFault::MissingEnumMember(variant.owner().clone()),
                                ));
                            }
                            let declaration = declarations[0].0.clone();
                            let selected = self
                                .graph
                                .selected_model_enum_members()
                                .filter(|(_, member)| {
                                    member.declaration_key == declaration
                                        && member.case.as_ref() == variant.case()
                                })
                                .collect::<Vec<_>>();
                            if selected.len() != 1 {
                                return Err(fault(
                                    &location,
                                    KeyFault::MissingEnumMember(variant.owner().clone()),
                                ));
                            }
                            (
                                variant.owner().clone(),
                                declaration,
                                selected[0].0.clone(),
                                variant.case().into(),
                                position,
                                shape.is_ordered(),
                            )
                        } else if let Some(member) = data
                            .enum_members()
                            .resolve(variant, self.exec.bounds(), self.exec.storage())
                            .map_err(stopped(&location))?
                        {
                            (
                                member.declaration(),
                                member.declaration(),
                                member.member(),
                                member.case().into(),
                                member.position(),
                                member.is_ordered(),
                            )
                        } else {
                            return Err(fault(
                                &location,
                                KeyFault::MissingEnumMember(variant.owner().clone()),
                            ));
                        };
                    if !enum_members_seen.insert(member_key.clone()) {
                        continue;
                    }
                    enum_member_facts.push((
                        source_declaration,
                        declaration,
                        member_key,
                        case,
                        ordinal,
                        ordered,
                    ));
                }
            }
        }

        Ok(super::ir::EqualityProducerIdentity::new(
            application,
            location,
            unit_ids,
            super::ir::EqualityTypeIdentityFacts::new(
                text_plan_type_nodes,
                enum_member_facts,
                unit_facts,
                operand_type_nodes,
            ),
        ))
    }

    /// Append a record value's members in declaration order up to its next
    /// present field, whose value it descends into, or key the value once
    /// every member is built. An absent or `null` field's member is the
    /// `none` literal of its `option` type.
    #[implements("FR-531-AC-65")]
    fn record_members<'n>(
        &mut self,
        mut frame: Box<RecordFrame<'n>>,
        frames: &mut Vec<LowerFrame<'n>>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let slots = frame.slots;
        while let Some(slot) = slots.get(frame.members.len()) {
            let Some(field) = frame.fields.get(frame.members.len()) else {
                break;
            };
            match slot {
                RecordSlot::<NodeId>::Present(value) => {
                    let value = frame.node.at(*value);
                    frames.push(LowerFrame::Record(frame));
                    return Ok(LowerStep::Descend(value));
                }
                RecordSlot::<NodeId>::Null | RecordSlot::<NodeId>::Absent => {
                    let option = field
                        .value_type()
                        .checked_copy(self.exec.bounds(), self.exec.storage())
                        .and_then(|payload| {
                            ValueType::option(payload, self.exec.bounds(), self.exec.storage())
                        })
                        .map_err(stopped(frame.node.location()))?;
                    let option = self.type_ref(&option, frame.node.location())?;
                    let member = MemberTerm::bound(
                        field.name(),
                        LeafTerm::literal_node(option, LiteralValue::None),
                    );
                    frame.members.push(CapturedMember {
                        term: member,
                        edge: None,
                    });
                }
            }
        }
        let RecordFrame {
            node,
            semantic_type,
            members,
            ..
        } = *frame;
        let children = members.iter().filter_map(|member| member.edge).collect();
        self.captured_value_node(
            node,
            "record_value",
            semantic_type,
            BodyTerm::aggregate(members.into_iter().map(|member| member.term).collect()),
            children,
        )
        .map(LowerStep::Lowered)
    }

    /// Hand the lowered `term` to `frame`, which descends into its next
    /// operand or keys its own node.
    #[implements("FR-531-AC-65")]
    #[implements("FSpec-FR-322-AC-659")]
    fn accept_term<'n>(
        &mut self,
        frame: LowerFrame<'n>,
        term: CapturedLeaf,
        binders: &mut Binders<'_>,
        frames: &mut Vec<LowerFrame<'n>>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let plain = Operation::plain;
        match frame {
            LowerFrame::Retain(node) => {
                self.retain_checked_node(node, &term.term);
                Ok(LowerStep::Lowered(term))
            }
            LowerFrame::Operands(mut frame) => {
                let term = self.lower_slot_selector(&frame, term)?;
                frame.terms.push(term);
                self.next_operand(frame, frames)
            }
            LowerFrame::Let(mut frame) => match frame.bound.take() {
                None => {
                    // An annotated `let` binds at its annotation (FSpec FR-149-AC-30);
                    // the value reaches it unconverted when its type is contained.
                    let value_type = match self.scope.facts.binder_annotation(frame.node) {
                        Some(annotation)
                            if self.scope.facts.lowered_value_type(frame.value)
                                == frame.value.value_type() =>
                        {
                            self.type_ref(&annotation, frame.node.location())?
                        }
                        _ => self.value_type_node(frame.value, binders)?,
                    };
                    let name = self.bind(binders, frame.slot, value_type, frame.node.location())?;
                    let binder = binders
                        .scope
                        .last()
                        .map(|binder| binder.parameter.clone())
                        .ok_or_else(|| fault(frame.node.location(), KeyFault::UnresolvedDraft))?;
                    frame.bound = Some((term, name, binder));
                    let body = frame.body;
                    frames.push(LowerFrame::Let(frame));
                    Ok(LowerStep::Descend(body))
                }
                Some((value, name, binder)) => {
                    binders.pop();
                    self.captured_application(
                        frame.node,
                        Operator::Let,
                        plain("filament.op.control.let"),
                        vec![
                            value.mapped(|value| MemberTerm::let_binding(name, value, binder)),
                            term.member(),
                        ],
                    )
                    .map(LowerStep::Lowered)
                }
            },
            LowerFrame::Binder(mut frame) => match frame.bound.take() {
                None => {
                    let location = frame.node.location();
                    let element = element_type(frame.source.value_type(), location)?;
                    let element = self.type_ref(element, location)?;
                    let name = self.bind(binders, frame.slot, element, location)?;
                    frame.bound = Some((term, name));
                    let body = frame.body;
                    frames.push(LowerFrame::Binder(frame));
                    Ok(LowerStep::Descend(body))
                }
                Some((source, name)) => {
                    binders.pop();
                    let BinderFrame {
                        node,
                        operator,
                        operation,
                        ..
                    } = *frame;
                    self.captured_application(
                        node,
                        operator,
                        operation,
                        vec![source.member(), term.bound(name)],
                    )
                    .map(LowerStep::Lowered)
                }
            },
            LowerFrame::Seq(mut frame) => {
                if frame.low_term.is_none() {
                    frame.low_term = Some(term);
                    let high = frame.high;
                    frames.push(LowerFrame::Seq(frame));
                    return self.seq_bound(high);
                }
                if frame.high_term.is_none() {
                    let location = frame.node.location();
                    // The binder is typed at the `integer_range` node
                    // `[lo_min, hi_max]` the checker bound it at (FSpec FR-322
                    // `seq`).
                    let binder_type = self
                        .scope
                        .facts
                        .binder_annotation(frame.node)
                        .ok_or_else(|| fault(location, KeyFault::UnresolvedDraft))?;
                    let binder_node = self.type_ref(&binder_type, location)?;
                    let name = self.bind(binders, frame.slot, binder_node, location)?;
                    frame.high_term = Some(term);
                    frame.bound = Some(name);
                    let body = frame.body;
                    frames.push(LowerFrame::Seq(frame));
                    return Ok(LowerStep::Descend(body));
                }
                let name = frame
                    .bound
                    .take()
                    .ok_or_else(|| fault(frame.node.location(), KeyFault::UnresolvedDraft))?;
                let (Some(low), Some(high)) = (frame.low_term.take(), frame.high_term.take())
                else {
                    return Err(fault(frame.node.location(), KeyFault::UnresolvedDraft));
                };
                binders.pop();
                let leaves = self.leaves(
                    LeafSource::ResultInner(frame.node.value_type()),
                    frame.node.location(),
                )?;
                let ValueType::Collection(sequence) = frame.node.value_type() else {
                    return Err(fault(frame.node.location(), KeyFault::UnresolvedDraft));
                };
                let member = self.type_argument(sequence.element(), frame.node.location())?;
                self.captured_application(
                    frame.node,
                    Operator::Collection,
                    Operation {
                        leaves,
                        member: Some(member),
                        ..plain("filament.op.collection.seq")
                    },
                    vec![low.member(), high.member(), term.bound(name)],
                )
                .map(LowerStep::Lowered)
            }
            LowerFrame::Attribute {
                node,
                object,
                name,
                explicit_deref,
            } => {
                let dereferenced = self.captured_typed_application(
                    node.location(),
                    object.clone(),
                    Operator::Deref,
                    plain("filament.op.model.deref"),
                    vec![MemberTerm::Leaf(term.term)],
                    term.edge.into_iter().collect(),
                )?;
                let name = binding_name(name, node.location(), self.exact())?;
                self.captured_application(
                    node,
                    Operator::Query,
                    Operation {
                        member: Some(Member::Field {
                            declaration: object,
                            name,
                            explicit_deref: Some(explicit_deref),
                            population: None,
                        }),
                        ..plain("filament.op.record.project")
                    },
                    vec![dereferenced.member()],
                )
                .map(LowerStep::Lowered)
            }
            LowerFrame::Record(mut frame) => {
                if let Some(field) = frame.fields.get(frame.members.len()) {
                    let member = term.bound(field.name());
                    frame.members.push(member);
                }
                self.record_members(frame, frames)
            }
            LowerFrame::Fold(frame) => self.accept_fold(frame, term, binders, frames),
            LowerFrame::Case(frame) => self.accept_case(frame, term, binders, frames),
            LowerFrame::SlotDomain { node, field } => {
                let NodeKind::Field { operand, .. } = node.kind() else {
                    return Err(fault(node.location(), KeyFault::UnresolvedDraft));
                };
                let (_, _, domain) = self.slot_domain(
                    node.at(*operand).value_type(),
                    &field,
                    &term,
                    node.location(),
                )?;
                Ok(LowerStep::Lowered(domain))
            }
            LowerFrame::SlotPresence { node, field, all } => {
                let NodeKind::SlotPresence { reference, .. } = node.kind() else {
                    return Err(fault(node.location(), KeyFault::UnresolvedDraft));
                };
                let (place, selector, domain) = self.slot_domain(
                    node.at(*reference).value_type(),
                    &field,
                    &term,
                    node.location(),
                )?;
                let name = "slot";
                let parameter =
                    self.parameter(name, binders.scope.len(), selector, node.location())?;
                let boolean = self.type_node(&ValueType::Boolean, node.location())?;
                let body = self.captured_typed_application(
                    node.location(),
                    boolean,
                    Operator::Present,
                    Operation::plain("filament.op.option.present"),
                    vec![
                        MemberTerm::Leaf(LeafTerm::reference(place)),
                        MemberTerm::Leaf(term.term),
                        MemberTerm::Leaf(LeafTerm::reference(parameter)),
                    ],
                    term.edge.into_iter().collect(),
                )?;
                let boolean = self.type_node(&ValueType::Boolean, node.location())?;
                self.captured_typed_application(
                    node.location(),
                    boolean,
                    Operator::Quantify,
                    Operation::plain(if all {
                        "filament.op.collection.forall"
                    } else {
                        "filament.op.collection.exists"
                    }),
                    vec![
                        MemberTerm::Leaf(domain.term),
                        MemberTerm::bound(name, body.term),
                    ],
                    [domain.edge, body.edge].into_iter().flatten().collect(),
                )
                .map(LowerStep::Lowered)
            }
        }
    }

    /// The positional slot domain's selector type is the Integer scalar.
    /// Preserve the checked range proof on the source Index and convert its
    /// bounded operand only when writing the admitted selector term.
    #[implements("FR-230-AC-67", "FSpec-FR-772-AC-4")]
    fn lower_slot_selector(
        &mut self,
        frame: &OperandsFrame<'_>,
        term: CapturedLeaf,
    ) -> Result<CapturedLeaf, SemanticCheckRefusal> {
        let node = frame.node;
        if frame.next <= 1
            || !matches!(node.kind(), NodeKind::PlaceReference { .. })
            || !matches!(node.value_type(), ValueType::Collection(_))
        {
            return Ok(term);
        }
        let Some(slot) = frame.operands.get(frame.next - 1) else {
            return Ok(term);
        };
        let NodeKind::Index {
            index,
            kind:
                filament_checked::node::IndexedKind::Sequence
                | filament_checked::node::IndexedKind::OrderedSet,
            ..
        } = node.at(slot).kind()
        else {
            return Ok(term);
        };
        let selector = node.at(*index);
        if !matches!(
            self.scope.facts.lowered_value_type(selector),
            ValueType::Int(_)
        ) {
            return Ok(term);
        }
        let location = selector.location();
        let integer = self.type_ref(&ValueType::Integer, location)?;
        let member = self.type_argument(&ValueType::Integer, location)?;
        self.captured_typed_application(
            location,
            integer,
            Operator::Convert,
            Operation {
                member: Some(member),
                ..Operation::plain("filament.op.numeric.convert")
            },
            vec![MemberTerm::Leaf(term.term)],
            term.edge.into_iter().collect(),
        )
    }

    /// The slot-domain application of the clock collection `field` of the
    /// object `owner` is a reference to, at the lowered owner `term`: its
    /// place template, the node of its slot selectors' type and the domain
    /// term.
    /// A `Sequence` is selected by position; a `Map` by its key type.
    #[implements("FR-531-AC-65")]
    fn slot_domain(
        &mut self,
        owner: &ValueType,
        field: &str,
        term: &CapturedLeaf,
        location: &Location,
    ) -> Result<(NodeKey, NodeKey, CapturedLeaf), SemanticCheckRefusal> {
        let ValueType::Reference(owner_type) = owner else {
            return Err(fault(location, KeyFault::UnresolvedDraft));
        };
        let (place, shape) = self
            .timed_place_slot(owner_type, field, location)?
            .ok_or_else(|| fault(location, KeyFault::UnresolvedDraft))?;
        let selector_type = if shape.is_map() {
            self.clock_map_key_type(owner_type, field, location)?
                .ok_or_else(|| {
                    refuse(
                        location,
                        CheckCause::UnsupportedFeature {
                            loci: vec![location.clone()],
                        },
                    )
                })?
        } else {
            ValueType::Integer
        };
        // A `Map` key of the checked model's `String` is written as the
        // `text` scalar, the one node the map's own `key` binding names.
        let selector = self.map_key_node(&selector_type, location)?;
        let domain_type = CollectionType::new(
            CollectionKind::Set,
            selector_type,
            shape.max().map(CardinalityBound::at_most),
        );
        let domain_type = self.collection_type(&domain_type, selector.clone(), location)?;
        let selector = require_admitted(selector, location)?;
        let domain = self.captured_typed_application(
            location,
            domain_type,
            Operator::Slots,
            Operation::plain("filament.op.option.slots"),
            vec![
                MemberTerm::Leaf(LeafTerm::reference(place.clone())),
                MemberTerm::Leaf(term.term.clone()),
            ],
            term.edge.into_iter().collect(),
        )?;
        Ok((place, selector, domain))
    }

    /// The declared members of the union `declaration`.
    fn union_members(
        &self,
        declaration: NodeKey,
        location: &Location,
    ) -> Result<&'a [UnionMemberDeclaration], SemanticCheckRefusal> {
        let scope: &'a Scope = self.scope;
        match scope
            .types()
            .composite(&declaration, self.exec.bounds(), self.exec.storage())
            .map_err(stopped(location))?
            .map(|c| c.shape())
        {
            Some(CompositeShape::Union(members)) => Ok(members),
            Some(CompositeShape::Record(_) | CompositeShape::Tuple(_)) | None => {
                Err(union_fault(location, "union-declaration"))
            }
        }
    }

    /// The declared member at position `member` of the union `declaration`.
    fn union_member(
        &self,
        declaration: NodeKey,
        member: usize,
        location: &Location,
    ) -> Result<&'a UnionMemberDeclaration, SemanticCheckRefusal> {
        self.union_members(declaration, location)?
            .get(member)
            .ok_or_else(|| union_fault(location, "union-member-position"))
    }

    /// The name of the member at position `member` of the union
    /// `declaration`.
    fn union_member_name(
        &self,
        declaration: NodeKey,
        member: usize,
        location: &Location,
    ) -> Result<&'a str, SemanticCheckRefusal> {
        Ok(self
            .union_member(declaration, member, location)?
            .identifier())
    }

    /// Hand a `case` its lowered scrutinee, or the lowered body of its open
    /// arm.
    #[implements("FR-531-AC-65")]
    fn accept_case<'n>(
        &mut self,
        mut frame: Box<CaseFrame<'n>>,
        term: CapturedLeaf,
        binders: &mut Binders<'_>,
        frames: &mut Vec<LowerFrame<'n>>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let location = frame.node.location();
        match frame.open.take() {
            None if frame.scrutinee.is_none() => frame.scrutinee = Some(term),
            None => return Err(union_fault(location, "case-arm-body-unexpected")),
            Some(open) => {
                let at = frame.lowered.len();
                let arm = frame
                    .arms
                    .get(at)
                    .ok_or_else(|| union_fault(location, "case-arm-position"))?;
                for _ in &arm.binders {
                    binders.pop();
                }
                let name =
                    self.union_member_name(frame.declaration.clone(), arm.member, location)?;
                let parameters = GroupTerm::references_nodes(open.parameters);
                frame.lowered.push(term.mapped(|term| {
                    MemberTerm::binding(
                        name,
                        BindingValue::Tuple(TupleTerm::new(vec![
                            TupleMember::Group(parameters),
                            TupleMember::Leaf(term),
                        ])),
                    )
                }))
            }
        }
        self.open_arm(frame, binders, frames)
    }

    /// Bind the next arm's payload binders and descend into its body, or key
    /// the `case` node once every arm is lowered.
    #[implements("FR-531-AC-65")]
    fn open_arm<'n>(
        &mut self,
        mut frame: Box<CaseFrame<'n>>,
        binders: &mut Binders<'_>,
        frames: &mut Vec<LowerFrame<'n>>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let node = frame.node;
        let location = node.location();
        let Some(arm) = frame.arms.get(frame.lowered.len()) else {
            let CaseFrame {
                scrutinee, lowered, ..
            } = *frame;
            let scrutinee = scrutinee.ok_or_else(|| union_fault(location, "case-scrutinee"))?;
            let mut arguments = Vec::with_capacity(lowered.len() + 1);
            arguments.push(scrutinee.member());
            arguments.extend(lowered);
            return self
                .captured_application(
                    node,
                    Operator::Case,
                    Operation::plain("filament.op.control.case"),
                    arguments,
                )
                .map(LowerStep::Lowered);
        };
        let member = self.union_member(frame.declaration.clone(), arm.member, location)?;
        let payload = member.positions();
        if payload.len() != arm.binders.len() {
            return Err(union_fault(location, "case-arm-binders"));
        }
        let mut parameters = Vec::with_capacity(payload.len());
        for (slot, value_type) in arm.binders.iter().zip(payload) {
            let semantic_type = self.type_ref(value_type, location)?;
            self.bind(binders, *slot, semantic_type, location)?;
            let parameter = binders
                .find(*slot)
                .map(|binder| binder.parameter.clone())
                .ok_or_else(|| union_fault(location, "case-arm-binder"))?;
            parameters.push(parameter);
        }
        frame.open = Some(OpenArm { parameters });
        let body = node.at(arm.body);
        frames.push(LowerFrame::Case(frame));
        Ok(LowerStep::Descend(body))
    }

    /// Hand a `fold`/`reduce` its lowered source, identity or step.
    #[implements("FR-531-AC-65")]
    fn accept_fold<'n>(
        &mut self,
        mut frame: Box<FoldFrame<'n>>,
        term: CapturedLeaf,
        binders: &mut Binders<'_>,
        frames: &mut Vec<LowerFrame<'n>>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        let (source, identity) = match std::mem::replace(&mut frame.stage, FoldStage::Source) {
            FoldStage::Source => match frame.identity {
                Some(identity) => {
                    frame.stage = FoldStage::Identity(term);
                    frames.push(LowerFrame::Fold(frame));
                    return Ok(LowerStep::Descend(identity));
                }
                None => (term, None),
            },
            FoldStage::Identity(source) => (source, Some(term)),
            FoldStage::Step {
                source,
                identity,
                accumulator,
                binder,
            } => {
                binders.pop();
                binders.pop();
                let node = frame.node;
                let member = self.aliased_type_argument(node)?;
                let mut arguments = vec![
                    source.member(),
                    term.mapped(|term| {
                        MemberTerm::binding(accumulator, BindingValue::named_leaf(binder, term))
                    }),
                ];
                let identity_name = match identity {
                    Some(identity) => {
                        arguments.push(identity.member());
                        "filament.op.collection.fold"
                    }
                    None => "filament.op.collection.reduce",
                };
                return self
                    .captured_application(
                        node,
                        Operator::Collection,
                        Operation {
                            member: Some(member),
                            ..Operation::plain(identity_name)
                        },
                        arguments,
                    )
                    .map(LowerStep::Lowered);
            }
        };
        // The source and identity are lowered: bind the accumulator and the
        // element, then lower the step under them.
        let node = frame.node;
        let element = element_type(frame.source.value_type(), node.location())?;
        let element = self.type_ref(element, node.location())?;
        let accumulator_type = self.type_ref(node.value_type(), node.location())?;
        let accumulator = self.bind(
            binders,
            frame.accumulator,
            accumulator_type,
            node.location(),
        )?;
        let binder = self.bind(binders, frame.binder, element, node.location())?;
        frame.stage = FoldStage::Step {
            source,
            identity,
            accumulator,
            binder,
        };
        let step = frame.step;
        frames.push(LowerFrame::Fold(frame));
        Ok(LowerStep::Descend(step))
    }

    /// A literal's node: `value`/`literal` for a Boolean, integer, rational,
    /// quantity or absent option, the enum member's nominal node for an
    /// enum member.
    fn literal(
        &mut self,
        node: CheckedNode<'_>,
        value: &Value,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        self.literal_as(node, value, node.value_type(), None)
    }

    /// A `seq` bound (FSpec FR-322 `seq`): an integer literal is a literal
    /// node typed at the one-value range `Int[v, v]`, since the reader takes
    /// each bound's extremes from its `integer_range` type node; any other
    /// bound lowers as the term it is.
    fn seq_bound<'n>(
        &mut self,
        bound: CheckedNode<'n>,
    ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
        if let NodeKind::Literal(CheckedLiteral(value @ Value::Integer(integer))) = bound.kind() {
            let exact = self.exact();
            let interval = exact
                .copy(integer)
                .and_then(|lower| Ok((lower, exact.copy(integer)?)))
                .and_then(|(lower, upper)| exact.interval(lower, upper))
                .map_err(stopped(bound.location()))?;
            let term = self.literal_as(bound, value, &ValueType::Int(interval), None)?;
            self.retain_checked_node(bound, &term);
            return Ok(LowerStep::Lowered(CapturedLeaf::atomic(term)));
        }
        Ok(LowerStep::Descend(bound))
    }

    /// A reference literal's canonical typed leaf, retaining its decoded key
    /// as a string value under the declared reference type.
    fn reference_literal(
        &mut self,
        node: CheckedNode<'_>,
        identity: &[u8],
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let identity = std::str::from_utf8(identity).map_err(|_| {
            fault(
                node.location(),
                KeyFault::StageFault(filament_semantic_value::catalog::InternalFault::new(
                    "FR-1000",
                    "reference-literal-identity-is-utf8",
                )),
            )
        })?;
        let ty = self.type_ref(node.value_type(), node.location())?;
        self.value_node(
            node,
            "literal",
            ty.clone(),
            BodyTerm::literal_node(
                ty,
                LiteralValue::Reference(
                    identity.bytes().map(|byte| format!("{byte:02x}")).collect(),
                ),
            ),
        )
    }

    /// [`Self::literal`] typed at the bare `scalar` type node when one is
    /// given, else at the node of `declared`, which a literal
    /// admitted into a declared type (an extension clause's `Int[1, 3650]`)
    /// carries instead of the narrower type of the value alone.
    fn literal_as(
        &mut self,
        node: CheckedNode<'_>,
        value: &Value,
        declared: &ValueType,
        scalar: Option<&'static str>,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        self.literal_at(node.location(), value, declared, scalar)
    }

    /// The literal term of `value` typed at `declared`, located at
    /// `location`: a `literal` node, or an enum member's `enum_value` node.
    #[implements("FR-093-AC-33", "FR-093-AC-50")]
    pub(super) fn literal_at(
        &mut self,
        location: &Location,
        value: &Value,
        declared: &ValueType,
        scalar: Option<&'static str>,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        if let Value::Enum(member) = value {
            // FR-093: the enum member's FSpec `enum_value` node, whose
            // key is its `VariantId` (ADR-013 O-14). A model variant
            // type's nodes are built where it is first named, here.
            self.type_ref(declared, location)?;
            let variant = member.variant();
            let key = crate::value::enumeration::enum_value_key_in(
                &self.package_name,
                variant.owner(),
                variant.case(),
                self.exec.bounds(),
                self.exec.storage(),
            )
            .map_err(stopped(location))?;
            self.record(key.clone(), OccurrenceRole::Expression, location.clone())?;
            return Ok(LeafTerm::reference_node(key.into()));
        }
        let literal = Self::literal_value(self.exact(), location, value, scalar)?;
        let semantic_type = match scalar {
            Some(form) => NodeRef::from(self.scalar(form, location)?),
            None => self.type_ref(declared, location)?,
        };
        self.value_node_at(
            location,
            "literal",
            semantic_type.clone(),
            BodyTerm::literal_node(semantic_type, literal),
        )
    }

    /// The `literal` term value of `value`: the one value-to-literal decision
    /// a checked literal node and a refinement history row's inline initial
    /// both use.
    #[implements("FR-093-AC-33", "FR-093-AC-50")]
    pub(super) fn literal_value(
        exact: super::exact_ops::Exact<'_>,
        location: &Location,
        value: &Value,
        scalar: Option<&'static str>,
    ) -> Result<LiteralValue, SemanticCheckRefusal> {
        Ok(match value {
            Value::Boolean(value) => LiteralValue::Boolean(*value),
            Value::Integer(value) => LiteralValue::Integer(
                exact
                    .copy(value)
                    .and_then(|value| exact.retain(value))
                    .map_err(stopped(location))?,
            ),
            Value::Rational(value) => LiteralValue::Rational(
                exact
                    .copy_rational(value)
                    .and_then(|value| exact.retain(value))
                    .map_err(stopped(location))?,
            ),
            Value::Decimal(value) => LiteralValue::decimal(value, exact.bounds(), exact.storage())
                .map_err(stopped(location))?,
            Value::Float(value) => match value.width() {
                filament_exact::IeeeWidth::Binary32 => {
                    LiteralValue::Float32Bits(value.bits() as u32)
                }
                filament_exact::IeeeWidth::Binary64 => LiteralValue::Float64Bits(value.bits()),
            },
            Value::Enum(member) => LiteralValue::Enum(member.variant().case().to_owned()),
            // FR-093-AC-33: a quantity literal is a `quantity` literal typed
            // by its unit's node; the magnitude is already reduced.
            Value::Quantity(quantity) => LiteralValue::Quantity(
                exact
                    .copy_rational(quantity.magnitude())
                    .and_then(|magnitude| exact.retain(magnitude))
                    .map_err(stopped(location))?,
            ),
            // `absent` (STD-493 ruling): FSpec FR-322's `none` literal,
            // typed by its option node.
            Value::Option(option) if option.payload().is_none() => LiteralValue::None,
            // FR-093-AC-50: Text retains the profile-normalized sequence,
            // while its semantic type points at the declared text_bounds node.
            Value::Text(value) => LiteralValue::Text(value.retained().to_owned()),
            Value::Option(_)
            | Value::Composite(_)
            | Value::Collection(_)
            | Value::Reference(_)
            | Value::ClockReference(_)
            | Value::Population(_)
            | Value::Union(_)
            | Value::UnavailableSequenceOccurrence => {
                return Err(fault(location, KeyFault::UnbuiltLiteral));
            }
            Value::Map(_) => return Err(Self::unbuilt_map_literal(location)),
            Value::Uuid(value) => LiteralValue::Uuid(*value),
            Value::Timestamp(value) => LiteralValue::Timestamp(*value),
            Value::Bytes(value) => {
                LiteralValue::Bytes(value.iter().map(|byte| format!("{byte:02x}")).collect())
            }
            Value::JsonObject(value) => LiteralValue::JsonObject(value.canonical_text().to_owned()),
            // A string written for a `Text` clause is a text literal of the
            // bare `text` scalar (IR joins the two).
            Value::String(value) if scalar == Some("text") => {
                LiteralValue::Text(value.as_str().to_owned())
            }
            Value::String(value) => LiteralValue::String(value.as_str().to_owned()),
        })
    }

    fn unbuilt_map_literal(location: &Location) -> SemanticCheckRefusal {
        refuse(
            location,
            CheckCause::PopulationFormNotChecked { what: "map" },
        )
    }

    /// The `record.project` member naming `field` (FR-359 item 2): the node
    /// of the record the read is typed at, and the field's name there.
    fn field_member(
        &mut self,
        field: &RecordField,
        location: &Location,
    ) -> Result<Member, SemanticCheckRefusal> {
        let name = binding_name(field.name(), location, self.exact())?;
        let node = self.composite_type_node(field.declaration(), location)?;
        Ok(Member::Field {
            declaration: self.declared_member_key(node, location)?,
            name,
            explicit_deref: None,
            population: None,
        })
    }

    /// The key of the composite `node` names, which a member holds as a
    /// plain key. A composite that reaches itself is still a draft while
    /// its functions are lowered; its key is its declared path at ordinal
    /// 0, which settle checks it is minted at.
    fn declared_member_key(
        &mut self,
        node: NodeRef,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let mut handle = match node {
            NodeRef::Admitted(key) => return Ok(key),
            NodeRef::Pending(handle) => handle,
        };
        while let Some(Some(NodeRef::Pending(next))) = self.placeholders.get(&handle) {
            handle = *next;
        }
        let Some(draft) = self.drafts.get(&handle) else {
            return Err(fault(location, KeyFault::UnresolvedDraft));
        };
        let exact = super::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage());
        let key = admitted_step_relation_key(&self.package_name, &draft.content, location, exact)?;
        self.peeked_declarations.insert(handle, key.clone());
        Ok(key)
    }

    /// The equality operation for operands of `compared` type (FR-093
    /// `Equality` row).
    #[implements("FSpec-FR-322-AC-481")]
    fn equality(
        &mut self,
        compared: &ValueType,
        suffix: &str,
        location: &Location,
    ) -> Result<Operation, SemanticCheckRefusal> {
        let family = match compared {
            ValueType::Boolean => "boolean",
            ValueType::Integer | ValueType::Int(_) => "integer",
            ValueType::Rational(_) => "rational",
            ValueType::Decimal(_) => "decimal",
            ValueType::Text(text) => {
                let law = self.law(LawRole::TextProfile, location)?;
                return Ok(Operation {
                    laws: vec![law],
                    mode: Some(OperationMode::TextProfile(text.profile())),
                    ..Operation::plain(&format!("filament.op.text.{suffix}"))
                });
            }
            ValueType::Enum(_) => "enum",
            ValueType::Quantity(_) | ValueType::BoundedQuantity(_) => "quantity",
            ValueType::ClockReference => "clock_reference",
            ValueType::Reference(_) => "reference",
            // FR-497-AC-2: the checker refuses a carried quantity `=` operand
            // before lowering.
            ValueType::CarriedQuantity(_) => {
                return Err(refuse(
                    location,
                    CheckCause::IllTyped(filament_exact::IllTypedCause::OperatorIneligible),
                ));
            }
            // FR-093 "Native scalar equality": no law, mode, member or
            // leaves, and no text-profile selection.
            ValueType::String => "string",
            ValueType::Uuid => "uuid",
            ValueType::Timestamp => "timestamp",
            ValueType::Bytes => "bytes",
            ValueType::JsonObject => "json_object",
            // FSpec FR-322 "Equality": a bare step identity (the checker-local
            // identity type) compares by `step_identity.eq`/`.ne`, with no law,
            // mode or leaves. An `Option` of an identity stays `structural`.
            ValueType::Composite(key)
                if crate::check::step_read::identity_of_key(key).is_some() =>
            {
                return Ok(Operation::plain(&format!(
                    "filament.op.step_identity.{suffix}"
                )));
            }
            ValueType::Option(_)
            | ValueType::Composite(_)
            | ValueType::Collection(_)
            | ValueType::Map(_) => {
                let leaves = self.leaves(LeafSource::Compared(compared), location)?;
                return Ok(Operation {
                    leaves,
                    ..Operation::plain(&format!("filament.op.structural.{suffix}"))
                });
            }
            // FR-322: IEEE values have no `eq`/`ne`; the checker admits
            // none, so a float operand here is ill-typed.
            ValueType::Float(_) => {
                return Err(refuse(
                    location,
                    CheckCause::IllTyped(filament_exact::IllTypedCause::OperatorIneligible),
                ));
            }
            // FR-153: a population is never an equality operand; the
            // checker refuses one before lowering.
            ValueType::Population(_) => {
                return Err(refuse(
                    location,
                    CheckCause::IllTyped(filament_exact::IllTypedCause::OperatorIneligible),
                ));
            }
        };
        Ok(Operation::plain(&format!("filament.op.{family}.{suffix}")))
    }
}

/// The text profile of a text type.
fn text_profile(value_type: &ValueType) -> Option<TextProfile> {
    match value_type {
        ValueType::Text(text) => Some(text.profile()),
        _ => None,
    }
}

/// The element type of a collection type.
fn element_type<'v>(
    value_type: &'v ValueType,
    location: &Location,
) -> Result<&'v ValueType, SemanticCheckRefusal> {
    match value_type {
        ValueType::Collection(collection) => Ok(collection.element()),
        _ => Err(refuse(
            location,
            CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
        )),
    }
}

/// The order to lower a package's functions in (FR-092 "Recursion
/// groups"): each group of functions that call each other, every callee's
/// group before its callers' (a call node's key hashes its callee's key,
/// FR-093).
pub(crate) fn lowering_order(callees: &[Vec<usize>]) -> Vec<FunctionGroup> {
    let count = callees.len();
    let edges: Vec<Vec<usize>> = callees
        .iter()
        .map(|callees| {
            callees
                .iter()
                .copied()
                .filter(|callee| *callee < count)
                .collect()
        })
        .collect();
    strongly_connected(&edges)
        .into_iter()
        .map(|mut members| {
            members.sort_unstable();
            let recursive = members.len() > 1
                || members
                    .first()
                    .is_some_and(|member| edges[*member].contains(member));
            FunctionGroup { members, recursive }
        })
        .collect()
}

/// One step of lowering a unit's functions and protocols together.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum LoweringStep {
    /// A group of functions that call each other, or one function.
    Functions(FunctionGroup),
    /// The `index`-th protocol, whose callees and referenced protocols are
    /// all keyed before it.
    Protocol(usize),
    /// The `index`-th checked temporal clause, whose formula callees and
    /// protocol references are keyed before its node.
    Temporal(usize),
    /// A cyclic component of function calls and protocol references that
    /// holds a protocol (QSL-844): its protocols have no node, then its
    /// functions are lowered in their own order.
    Cycle {
        /// The component's protocols, ascending.
        protocols: Vec<usize>,
        /// The component's functions, each callee's group first.
        functions: Vec<FunctionGroup>,
        /// Temporal clauses in the component, ascending.
        temporals: Vec<usize>,
    },
}

/// The order to lower functions and protocols in (FR-093: a node's key
/// hashes the keys of the nodes it names, so each is keyed before the
/// nodes that name it). `function_edges[f]` are the functions `f` calls and
/// the protocols it refers to; `protocol_edges[p]` are the functions `p`'s
/// bodies call and the protocols they refer to.
pub(crate) fn dependency_order(
    function_edges: &[(Vec<usize>, Vec<usize>)],
    protocol_edges: &[(Vec<usize>, Vec<usize>, Vec<usize>)],
    temporal_edges: &[(Vec<usize>, Vec<usize>)],
) -> Vec<LoweringStep> {
    let functions = function_edges.len();
    let protocols = protocol_edges.len();
    let temporals = temporal_edges.len();
    let edges: Vec<Vec<usize>> = function_edges
        .iter()
        .map(|(called, referenced)| {
            called
                .iter()
                .copied()
                .filter(|callee| *callee < functions)
                .chain(
                    referenced
                        .iter()
                        .copied()
                        .filter(|protocol| *protocol < protocols)
                        .map(|protocol| functions + protocol),
                )
                .collect()
        })
        .chain(protocol_edges.iter().map(|(called, referenced, required)| {
            called
                .iter()
                .copied()
                .filter(|callee| *callee < functions)
                .chain(
                    referenced
                        .iter()
                        .copied()
                        .filter(|protocol| *protocol < protocols)
                        .map(|protocol| functions + protocol),
                )
                .chain(
                    required
                        .iter()
                        .copied()
                        .filter(|temporal| *temporal < temporals)
                        .map(|temporal| functions + protocols + temporal),
                )
                .collect()
        }))
        .chain(temporal_edges.iter().map(|(called, referenced)| {
            called
                .iter()
                .copied()
                .filter(|callee| *callee < functions)
                .chain(
                    referenced
                        .iter()
                        .copied()
                        .filter(|protocol| *protocol < protocols)
                        .map(|protocol| functions + protocol),
                )
                .collect()
        }))
        .collect();
    let mut steps = Vec::new();
    for mut members in strongly_connected(&edges) {
        members.sort_unstable();
        let (members_functions, members_non_functions): (Vec<usize>, Vec<usize>) =
            members.iter().partition(|member| **member < functions);
        let (members_protocols, members_temporals): (Vec<usize>, Vec<usize>) =
            members_non_functions
                .into_iter()
                .partition(|member| *member < functions + protocols);
        let protocol_indices: Vec<usize> = members_protocols
            .iter()
            .map(|member| member - functions)
            .collect();
        let temporal_indices: Vec<usize> = members_temporals
            .iter()
            .map(|member| member - functions - protocols)
            .collect();
        if members_protocols.is_empty() {
            if members_functions.is_empty()
                && temporal_indices.len() == 1
                && members
                    .first()
                    .is_some_and(|member| !edges[*member].contains(member))
            {
                steps.push(LoweringStep::Temporal(temporal_indices[0]));
                continue;
            }
            if !temporal_indices.is_empty() {
                let local: Vec<Vec<usize>> = members_functions
                    .iter()
                    .map(|member| {
                        function_edges[*member]
                            .0
                            .iter()
                            .filter_map(|callee| members_functions.iter().position(|m| m == callee))
                            .collect()
                    })
                    .collect();
                let groups = lowering_order(&local)
                    .into_iter()
                    .map(|group| FunctionGroup {
                        members: group
                            .members
                            .into_iter()
                            .map(|member| members_functions[member])
                            .collect(),
                        recursive: group.recursive,
                    })
                    .collect();
                steps.push(LoweringStep::Cycle {
                    protocols: Vec::new(),
                    functions: groups,
                    temporals: temporal_indices,
                });
                continue;
            }
            let recursive = members_functions.len() > 1
                || members_functions
                    .first()
                    .is_some_and(|member| edges[*member].contains(member));
            steps.push(LoweringStep::Functions(FunctionGroup {
                members: members_functions,
                recursive,
            }));
            continue;
        }
        let cyclic = members.len() > 1
            || members
                .first()
                .is_some_and(|member| edges[*member].contains(member));
        if !cyclic {
            steps.extend(protocol_indices.into_iter().map(LoweringStep::Protocol));
            continue;
        }
        // The functions of the component, ordered by their calls alone.
        let local: Vec<Vec<usize>> = members_functions
            .iter()
            .map(|member| {
                function_edges[*member]
                    .0
                    .iter()
                    .filter_map(|callee| members_functions.iter().position(|m| m == callee))
                    .collect()
            })
            .collect();
        let groups = lowering_order(&local)
            .into_iter()
            .map(|group| FunctionGroup {
                members: group
                    .members
                    .into_iter()
                    .map(|member| members_functions[member])
                    .collect(),
                recursive: group.recursive,
            })
            .collect();
        steps.push(LoweringStep::Cycle {
            protocols: protocol_indices,
            functions: groups,
            temporals: temporal_indices,
        });
    }
    steps
}

/// The strongly connected components of the graph `edges` (Tarjan's
/// algorithm, with an explicit stack), each component after every
/// component it has an edge to.
pub(super) fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    super::scc::components(edges, &mut super::scc::Unbounded)
        .expect("SCC discovery over checked adjacency succeeds")
}

/// The strongly connected components of `edges`, polling at each root and
/// examined edge with the corresponding source vertex.
fn strongly_connected_with_poll(
    edges: &[Vec<usize>],
    mut poll: impl FnMut(usize) -> Result<(), SemanticCheckRefusal>,
) -> Result<Vec<Vec<usize>>, SemanticCheckRefusal> {
    struct LoweringStepBound<F>(F);

    impl<F> super::scc::VisitBound for LoweringStepBound<F>
    where
        F: FnMut(usize) -> Result<(), SemanticCheckRefusal>,
    {
        type Error = SemanticCheckRefusal;

        fn poll(&mut self) -> Result<(), Self::Error> {
            Ok(())
        }

        fn visit(&mut self, row: usize) -> Result<(), Self::Error> {
            (self.0)(row)
        }

        fn reserve_entries(&mut self, _amount: u128) -> Result<(), Self::Error> {
            Ok(())
        }
    }

    let mut provision = LoweringStepBound(&mut poll);
    super::scc::components(edges, &mut provision).map_err(lowering_scc_error)
}

include!("lowering/scc_error.rs");

/// Whether `content` is a `compound_unit` scalar type. The form is the FR-322
/// wire spelling the node was built with.
#[ix_trace_rs::string_edge]
fn is_compound_unit(content: &NodeContent) -> bool {
    content.semantic_form == "compound_unit"
}

/// Whether `content` is a `composite_type` map. The form is the FR-322 wire
/// spelling the node was built with.
#[ix_trace_rs::string_edge]
fn is_map(content: &NodeContent) -> bool {
    content.semantic_form == "map"
}

/// The operand segments of a derived node's path (FSpec FR-322: `[node_tag,
/// semantic_form, ...operands]`, each operand a string or an operand node's
/// key). A `reference`, `option` or collection type names its target; a
/// compound unit names each `(unit, exponent)` term. A value, expression,
/// temporal, hybrid or bounded-domain node names what its body walks: binding
/// names, a literal's type node and text, referenced nodes, an application's operation identity, its
/// member's operands (declaring node, name, population, alias or interval,
/// as the member kind has them), its laws' definition identities,
/// its operator and result type, and last the node's semantic type. Every
/// other derived node has no operands: equal content is one node, and a
/// repeat of its path takes the next producer ordinal. Expression and temporal
/// computation nodes keep every walked operand, repeats included: operand
/// positions distinguish their content, so dropping a repeated position would
/// give different computations one path and source-order ordinals. Value,
/// hybrid and bounded-domain nodes retain their compact first-occurrence
/// spelling; this computation-key rule does not revise their encodings. A
/// decimal or integer range retains repeated text, so equal bounds repeat.
#[implements(
    "FSpec-FR-322-AC-545",
    "FSpec-FR-322-AC-546",
    "FSpec-FR-322-AC-548",
    "FSpec-FR-322-AC-659"
)]
#[ix_trace_rs::string_edge]
#[implements("FR-105-AC-20")]
/// A copy of a derived node's `operands`, observing `bounds` per segment.
fn copy_operands(
    operands: &[filament_exact::PathSegment],
    bounds: &filament_exact::Bounds,
) -> Result<Vec<filament_exact::PathSegment>, filament_exact::Stop> {
    use filament_exact::PathSegment;
    operands
        .iter()
        .map(|operand| {
            bounds.poll()?;
            Ok(match operand {
                PathSegment::Text(text) => PathSegment::Text(text.clone()),
                PathSegment::Node(key) => PathSegment::Node(key.clone()),
            })
        })
        .collect()
}

fn derived_operands(
    content: &NodeContent,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Vec<filament_exact::PathSegment>, filament_exact::Stop> {
    use filament_exact::PathSegment;
    // The carrier is keyed by the protocol it names, not just by the
    // reference expression's source path (FR-092-AC-17).
    // A step identity read is keyed by its field and the node it reads, and
    // an identity type by its kind (FSpec FR-322 "Protocol step identity
    // reads").
    if let BodyTerm::StepRead(term) = &content.body {
        return Ok(match term.target() {
            Some(NodeRef::Admitted(target)) => vec![
                PathSegment::Text(crate::check::step_read::field_wire(term.field()).to_owned()),
                PathSegment::Node(target.clone()),
            ],
            Some(NodeRef::Pending(_)) => Vec::new(),
            None => vec![PathSegment::Text(
                crate::check::step_read::identity_spelling(term.field()).to_owned(),
            )],
        });
    }
    if content.node_tag == NodeTag::Protocol && content.semantic_form == "protocol_reference" {
        if let BodyTerm::Leaf(LeafTerm::Reference {
            target: NodeRef::Admitted(target),
        }) = &content.body
        {
            return Ok(vec![PathSegment::Node(target.clone())]);
        }
    }
    match (content.node_tag, content.semantic_form) {
        (NodeTag::Value, "map_value") => {
            let mut operands: Vec<_> = content
                .semantic_type
                .as_ref()
                .and_then(NodeRef::admitted)
                .cloned()
                .map(PathSegment::Node)
                .into_iter()
                .collect();
            operands.extend(content.body.leaves().into_iter().filter_map(|leaf| {
                leaf.reference_target()
                    .and_then(NodeRef::admitted)
                    .cloned()
                    .map(PathSegment::Node)
            }));
            return Ok(operands);
        }
        (NodeTag::Expression, "clock_predicate") => {
            if let Some(operands) = clock_predicate_body_operands(&content.body) {
                return Ok(operands);
            }
        }
        (NodeTag::TimedModel, "clock_constraint") => {
            if let Some(operands) = timed_body_operands(&content.body, exact)? {
                return Ok(operands);
            }
        }
        _ => {}
    }
    if content.node_tag == NodeTag::State {
        match (content.semantic_form, &content.body) {
            // A clause's name is no part of its identity, so neither is its
            // source position: its kind, anchor and condition tell clauses
            // apart whatever order they are written in.
            ("state_clause", BodyTerm::Application(application)) => {
                let mut operands = Vec::new();
                if let Some(Member::StateClause { clause, .. }) = &application.operation.member {
                    operands.push(PathSegment::Text(format!("{clause:?}").to_lowercase()));
                }
                if let Some(position) = application.operation.imported_operation_position() {
                    operands.push(PathSegment::Text("imported_operation".to_owned()));
                    operands.push(PathSegment::Text(position.to_string()));
                }
                for argument in application.arguments.iter().skip(1) {
                    if let MemberTerm::Leaf(LeafTerm::Reference {
                        target: NodeRef::Admitted(key),
                    }) = argument
                    {
                        operands.push(PathSegment::Node(key.clone()));
                    }
                }
                return Ok(operands);
            }
            // An operation's anchor is keyed by its declaring type and its
            // name, one node per operation whatever clause names it first.
            ("operation_anchor", BodyTerm::Aggregate(aggregate)) => {
                let mut operands = Vec::new();
                for member in &aggregate.members {
                    let MemberTerm::Binding(binding) = member else {
                        continue;
                    };
                    match (binding.name.as_str(), &binding.value) {
                        (
                            "context",
                            BindingValue::Leaf(LeafTerm::Reference {
                                target: NodeRef::Admitted(key),
                            }),
                        ) => operands.push(PathSegment::Node(key.clone())),
                        ("operation", BindingValue::Leaf(LeafTerm::Literal { value, .. })) => {
                            operands.push(PathSegment::Text(literal_operand_text(value, exact)?));
                        }
                        _ => {}
                    }
                }
                return Ok(operands);
            }
            // A state transition's path has its named operands before the
            // operation identity, selected profile, member operator,
            // operator and result type. It has no separate semantic-type
            // segment.
            ("transition", BodyTerm::Application(application)) => {
                let mut operands = Vec::new();
                for argument in &application.arguments {
                    let MemberTerm::Binding(binding) = argument else {
                        continue;
                    };
                    operands.push(PathSegment::Text(binding.name.clone()));
                    match &binding.value {
                        BindingValue::Leaf(LeafTerm::Reference {
                            target: NodeRef::Admitted(key),
                        }) => operands.push(PathSegment::Node(key.clone())),
                        BindingValue::Group(group) => {
                            for member in &group.members {
                                match member {
                                    GroupMember::Leaf(LeafTerm::Reference {
                                        target: NodeRef::Admitted(key),
                                    })
                                    | GroupMember::Binding(Binding {
                                        value:
                                            LeafTerm::Reference {
                                                target: NodeRef::Admitted(key),
                                            },
                                        ..
                                    }) => operands.push(PathSegment::Node(key.clone())),
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }
                operands.push(PathSegment::Text(
                    application.operation.identity().to_owned(),
                ));
                for law in application.operation.laws() {
                    operands.push(PathSegment::Text(law.definition.identity.clone()));
                }
                if let Some(Member::ProfileOperator { operator }) = application.operation.member() {
                    operands.push(PathSegment::Text(operator.as_str().to_owned()));
                }
                operands.push(PathSegment::Text(
                    crate::check::node_key::wire_name(application.operator).to_owned(),
                ));
                if let NodeRef::Admitted(result_type) = &application.result_type {
                    operands.push(PathSegment::Node(result_type.clone()));
                }
                return Ok(operands);
            }
            _ => {}
        }
    }
    if matches!(
        content.node_tag,
        NodeTag::Value
            | NodeTag::Expression
            | NodeTag::Temporal
            | NodeTag::Hybrid
            | NodeTag::BoundedDomain
    ) {
        return walked_operands(content, exact);
    }
    let BodyTerm::Aggregate(aggregate) = &content.body else {
        return Ok(Vec::new());
    };
    Ok(match content.node_tag {
        NodeTag::CompositeType => aggregate
            .members
            .iter()
            .filter_map(|member| match member {
                MemberTerm::Leaf(LeafTerm::Reference {
                    target: NodeRef::Admitted(key),
                }) => Some(PathSegment::Node(key.clone())),
                // A map names its key node then its value node, bound as
                // `key` and `value` (IR's reader checks both operands).
                MemberTerm::Binding(binding) if is_map(content) => match &binding.value {
                    BindingValue::Leaf(LeafTerm::Reference {
                        target: NodeRef::Admitted(key),
                    }) => Some(PathSegment::Node(key.clone())),
                    _ => None,
                },
                _ => None,
            })
            .collect(),
        NodeTag::ScalarType if is_compound_unit(content) => {
            // FSpec FR-322: one `(unit node, exponent)` pair per term, in
            // ascending root-unit node key.
            let mut terms: Vec<(&NodeKey, String)> = Vec::new();
            for member in &aggregate.members {
                let MemberTerm::Group(group) = member else {
                    continue;
                };
                let mut unit = None;
                let mut exponent = None;
                for entry in &group.members {
                    let GroupMember::Binding(binding) = entry else {
                        continue;
                    };
                    match (binding.name.as_str(), &binding.value) {
                        (
                            "unit",
                            LeafTerm::Reference {
                                target: NodeRef::Admitted(key),
                            },
                        ) => unit = Some(key),
                        ("exponent", LeafTerm::Literal { value, .. }) => {
                            exponent = Some(literal_operand_text(value, exact)?);
                        }
                        _ => {}
                    }
                }
                if let (Some(unit), Some(exponent)) = (unit, exponent) {
                    terms.push((unit, exponent));
                }
            }
            terms.sort_by(|left, right| left.0.cmp(right.0));
            terms
                .into_iter()
                .flat_map(|(unit, exponent)| {
                    [PathSegment::Node(unit.clone()), PathSegment::Text(exponent)]
                })
                .collect()
        }
        NodeTag::ScalarType if is_carried_quantity(content) => {
            carried_quantity_operands(aggregate, exact)?
        }
        NodeTag::ScalarType if is_bounded_quantity(content) => {
            bounded_quantity_operands(aggregate, exact)?
        }
        _ => Vec::new(),
    })
}

/// The key operands of a `clock_predicate` body (FSpec FR-322 "Clock-reading
/// predicate expression"): the parts as the body lists them, through the
/// layout the package writer keys the node with. `None` for a body that is
/// not the closed form, which keys as any other expression.
#[implements("FR-254-AC-14")]
fn clock_predicate_body_operands(body: &BodyTerm) -> Option<Vec<filament_exact::PathSegment>> {
    let BodyTerm::Aggregate(aggregate) = body else {
        return None;
    };
    let [MemberTerm::Binding(Binding {
        name,
        value: BindingValue::Tuple(tuple),
        ..
    })] = aggregate.members.as_slice()
    else {
        return None;
    };
    if name != "parts" {
        return None;
    }
    let mut parts: Vec<(&NodeKey, Vec<&NodeKey>)> = Vec::with_capacity(tuple.members.len());
    for member in &tuple.members {
        let TupleMember::Group(group) = member else {
            return None;
        };
        let (
            GroupMember::Binding(Binding {
                name,
                value:
                    LeafTerm::Reference {
                        target: NodeRef::Admitted(predicate),
                    },
                ..
            }),
            constraints,
        ) = group.members.split_first()?
        else {
            return None;
        };
        if name != "predicate" {
            return None;
        }
        let constraints = constraints
            .iter()
            .map(|member| match member {
                GroupMember::Leaf(LeafTerm::Reference {
                    target: NodeRef::Admitted(key),
                }) => Some(key),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        parts.push((predicate, constraints));
    }
    Some(super::clock_predicate_operands(parts))
}

/// The key operands of a closed timed body, as the package writer keys a
/// timed node: each binding's name, then the node a reference names, or the
/// type node and text of a literal, in body order. A `clock_constraint` and
/// the `clock_place` it names are their content, so a claim that names them
/// holds the key the writer gives them.
#[implements("FR-254-AC-14")]
fn timed_body_operands(
    body: &BodyTerm,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Option<Vec<filament_exact::PathSegment>>, filament_exact::Stop> {
    use filament_exact::PathSegment;

    /// The bounds literal texts are spelled under, and the first stop met.
    struct Spell<'e> {
        exact: super::exact_ops::Exact<'e>,
        stop: Option<filament_exact::Stop>,
    }

    fn leaf(term: &LeafTerm, out: &mut Vec<PathSegment>, spell: &mut Spell<'_>) -> Option<()> {
        match term {
            LeafTerm::Reference {
                target: NodeRef::Admitted(key),
            } => super::push_timed_reference(out, key),
            LeafTerm::Literal {
                ty: NodeRef::Admitted(ty),
                value,
            } => match literal_operand_text(value, spell.exact) {
                Ok(text) => super::push_timed_literal(out, ty, &text),
                Err(stop) => {
                    spell.stop = Some(stop);
                    return None;
                }
            },
            _ => return None,
        }
        Some(())
    }
    fn group(term: &GroupTerm, out: &mut Vec<PathSegment>, spell: &mut Spell<'_>) -> Option<()> {
        for member in &term.members {
            match member {
                GroupMember::Leaf(term) => leaf(term, out, spell)?,
                GroupMember::Binding(binding) => {
                    super::push_timed_binding(out, &binding.name);
                    leaf(&binding.value, out, spell)?;
                }
            }
        }
        Some(())
    }
    fn aggregate(
        term: &AggregateTerm,
        out: &mut Vec<PathSegment>,
        spell: &mut Spell<'_>,
    ) -> Option<()> {
        // A pending stack of members: a nested aggregate's members are pushed
        // in reverse, so they come before the members that follow it.
        let mut pending: Vec<&MemberTerm> = term.members.iter().rev().collect();
        while let Some(member) = pending.pop() {
            match member {
                MemberTerm::Leaf(term) => leaf(term, out, spell)?,
                MemberTerm::Group(term) => group(term, out, spell)?,
                MemberTerm::Binding(binding) => {
                    super::push_timed_binding(out, &binding.name);
                    match &binding.value {
                        BindingValue::Leaf(term) => leaf(term, out, spell)?,
                        BindingValue::Group(term) => group(term, out, spell)?,
                        BindingValue::Aggregate(term) => {
                            pending.extend(term.members.iter().rev());
                        }
                        BindingValue::Tuple(tuple) => {
                            for member in &tuple.members {
                                match member {
                                    TupleMember::Leaf(term) => leaf(term, out, spell)?,
                                    TupleMember::Group(term) => group(term, out, spell)?,
                                }
                            }
                        }
                        _ => return None,
                    }
                }
            }
        }
        Some(())
    }
    let BodyTerm::Aggregate(term) = body else {
        return Ok(None);
    };
    let mut operands = Vec::new();
    let mut spell = Spell { exact, stop: None };
    let closed = aggregate(term, &mut operands, &mut spell);
    match spell.stop {
        Some(stop) => Err(stop),
        None => Ok(closed.map(|()| operands)),
    }
}

/// Ordered endpoint text is retained even when both bounds are equal.
#[ix_trace_rs::string_edge]
fn retains_bound_text(content: &NodeContent) -> bool {
    const RANGE_FORMS: [&str; 3] = ["integer_range", "decimal_range", "collection_bounds"];
    content.node_tag == NodeTag::BoundedDomain
        && RANGE_FORMS.contains(&content.semantic_form)
}

/// Whether `content` is a `carried_quantity` scalar type (the FR-322 wire
/// spelling the node was built with).
#[ix_trace_rs::string_edge]
fn is_carried_quantity(content: &NodeContent) -> bool {
    content.semantic_form == "carried_quantity"
}

#[ix_trace_rs::string_edge]
fn is_bounded_quantity(content: &NodeContent) -> bool {
    content.semantic_form == "bounded_quantity"
}

/// The unit occurs once and each named endpoint retains its rational type.
fn bounded_quantity_operands(
    aggregate: &AggregateTerm,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Vec<filament_exact::PathSegment>, filament_exact::Stop> {
    use filament_exact::PathSegment;
    let mut operands = Vec::with_capacity(7);
    for member in &aggregate.members {
        let MemberTerm::Binding(binding) = member else {
            continue;
        };
        match &binding.value {
            BindingValue::Leaf(LeafTerm::Reference {
                target: NodeRef::Admitted(key),
            }) => {
                operands.push(PathSegment::Node(key.clone()));
            }
            BindingValue::Leaf(LeafTerm::Literal {
                ty: NodeRef::Admitted(ty),
                value,
            }) => {
                operands.push(PathSegment::Text(binding.name.clone()));
                operands.push(PathSegment::Node(ty.clone()));
                operands.push(PathSegment::Text(literal_operand_text(value, exact)?));
            }
            _ => {}
        }
    }
    Ok(operands)
}

/// FSpec FR-322 "Derived type forms and forwarding": the operands of a
/// `scalar_type`/`carried_quantity` path are `[U's node_id, C's node_id,
/// "rounding", T's node_id, "<mode>"]`, read from the node's `unit`,
/// `carrier` and `rounding` bindings, `T` the text type of the `rounding`
/// literal. A binding the body lacks contributes no operand, so a truncated
/// body gives the truncated path the strict reader refuses.
fn carried_quantity_operands(
    aggregate: &AggregateTerm,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Vec<filament_exact::PathSegment>, filament_exact::Stop> {
    use filament_exact::PathSegment;
    let mut unit = None;
    let mut carrier = None;
    let mut rounding = None;
    for member in &aggregate.members {
        let MemberTerm::Binding(binding) = member else {
            continue;
        };
        let BindingValue::Leaf(leaf) = &binding.value else {
            continue;
        };
        match (binding.name.as_str(), leaf) {
            (
                "unit",
                LeafTerm::Reference {
                    target: NodeRef::Admitted(key),
                },
            ) => unit = Some(key),
            (
                "carrier",
                LeafTerm::Reference {
                    target: NodeRef::Admitted(key),
                },
            ) => carrier = Some(key),
            (
                "rounding",
                LeafTerm::Literal {
                    ty: NodeRef::Admitted(text),
                    value,
                },
            ) => rounding = Some((text, literal_operand_text(value, exact)?)),
            _ => {}
        }
    }
    let mut operands = Vec::with_capacity(5);
    operands.extend(unit.map(|key| PathSegment::Node(key.clone())));
    operands.extend(carrier.map(|key| PathSegment::Node(key.clone())));
    if let Some((text, mode)) = rounding {
        operands.push(PathSegment::Text("rounding".to_owned()));
        operands.push(PathSegment::Node(text.clone()));
        operands.push(PathSegment::Text(mode));
    }
    Ok(operands)
}

/// An integer interval in canonical text (FSpec FR-322 "Formula intervals"):
/// `steps:<lo>..<hi>`, `steps:<lo>..inf` for an open end. An unbounded
/// operator has no interval operand.
fn interval_spelling(interval: filament_semantic_value::bound::TemporalInterval) -> String {
    use filament_semantic_value::bound::TemporalUpper;
    match interval.upper() {
        TemporalUpper::Finite(upper) => format!("steps:{}..{upper}", interval.lower()),
        TemporalUpper::Open => format!("steps:{}..inf", interval.lower()),
    }
}

/// A timed interval in canonical text (FSpec FR-322 "Formula intervals"):
/// `time:` then `[` or `(`, `<lo>..<hi>`, and `]` or `)`; each bound is its
/// exact decimal when the expansion terminates and `numerator/denominator`
/// otherwise; an open upper bound is `inf`.
fn timed_interval_spelling(
    timed: &crate::value::member::TimedMember,
    exact: super::exact_ops::Exact<'_>,
) -> Result<String, filament_exact::Stop> {
    let lower = if timed.lower_closed { '[' } else { '(' };
    let close = if timed.upper_closed { ']' } else { ')' };
    let upper = match &timed.upper {
        Some(upper) => exact_decimal_or_ratio(upper, exact)?,
        None => "inf".to_owned(),
    };
    Ok(format!(
        "time:{lower}{}..{upper}{close}",
        exact_decimal_or_ratio(&timed.lower, exact)?
    ))
}

/// `value` as its terminating decimal (no exponent, no trailing zero after
/// the point, `0` for zero), else as `numerator/denominator` in lowest terms.
fn exact_decimal_or_ratio(
    value: &filament_exact::Rational,
    exact: super::exact_ops::Exact<'_>,
) -> Result<String, filament_exact::Stop> {
    use filament_exact::{DivisionProfile, Integer};
    let law = DivisionProfile::Truncating;
    let denominator = value.denominator();
    // Strip the factors 2 and 5; the expansion terminates exactly when 1 remains.
    let mut rest = exact.copy(denominator)?;
    let (mut twos, mut fives) = (0_u64, 0_u64);
    for (factor, count) in [(2_i64, &mut twos), (5_i64, &mut fives)] {
        let factor = Integer::from(factor);
        while exact.remainder(law, &rest, &factor)?.is_zero() {
            rest = exact.quotient(law, &rest, &factor)?;
            *count += 1;
        }
    }
    if rest != Integer::one() {
        return exact.rational_text(value);
    }
    let places = twos.max(fives);
    let ten = Integer::from(10_i64);
    let mut scaled = exact.copy(value.numerator())?;
    for _ in 0..places {
        scaled = exact.mul(&scaled, &ten)?;
    }
    let digits = exact.quotient(law, &scaled, denominator)?;
    let negative = digits.is_negative();
    let mut text = exact.text(&exact.abs(&digits)?)?;
    let places = usize::try_from(places).unwrap_or(usize::MAX);
    if places > 0 {
        if text.len() <= places {
            text = format!("{}{text}", "0".repeat(places + 1 - text.len()));
        }
        text.insert(text.len() - places, '.');
    }
    if negative {
        text.insert(0, '-');
    }
    Ok(text)
}

/// The body-walk operands of [`derived_operands`].
#[implements("FR-093-AC-78")]
fn walked_operands(
    content: &NodeContent,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Vec<filament_exact::PathSegment>, filament_exact::Stop> {
    use filament_exact::{PathSegment, Stop};
    struct Walk<'e> {
        exact: super::exact_ops::Exact<'e>,
        /// The first stop a step met; the walk ends refused with it.
        stop: Option<Stop>,
        seen_text: HashSet<String>,
        seen_nodes: HashSet<NodeKey>,
        operands: Vec<PathSegment>,
        /// Whether a repeated text operand is kept: integer and decimal ranges
        /// retain each named bound even when its text equals another bound's,
        /// so only a repeated node is dropped.
        keep_text_repeats: bool,
        /// Whether every operand position is kept (a computation node).
        keep_repeats: bool,
    }
    impl Walk<'_> {
        fn fail(&mut self, stop: Stop) {
            self.stop.get_or_insert(stop);
        }
        fn first_sight(&mut self, segment: &PathSegment) -> bool {
            match segment {
                PathSegment::Text(text) => self.seen_text.insert(text.clone()),
                PathSegment::Node(key) => self.seen_nodes.insert(key.clone()),
            }
        }
        fn push(&mut self, segment: PathSegment) {
            let repeatable = self.keep_repeats
                || (self.keep_text_repeats && matches!(segment, PathSegment::Text(_)));
            if repeatable || self.first_sight(&segment) {
                self.operands.push(segment);
            }
        }
        fn spelled(&mut self, text: Result<String, Stop>) {
            match text {
                Ok(text) => self.text(&text),
                Err(stop) => self.fail(stop),
            }
        }
        fn text(&mut self, text: &str) {
            self.push(PathSegment::Text(text.to_owned()));
        }
        fn node(&mut self, node: &NodeRef) {
            if let NodeRef::Admitted(key) = node {
                self.push(PathSegment::Node(key.clone()));
            }
        }
        /// A dependency's declaration is no node of this graph, so it is
        /// named by its package and declaration path, all strings (FSpec
        /// FR-322 "Operand index segments": an index segment names a node
        /// of the same graph).
        fn dependency(&mut self, node: &NodeRef) {
            let NodeRef::Admitted(key) = node else {
                return;
            };
            if !self.keep_repeats && !self.seen_nodes.insert(key.clone()) {
                return;
            }
            self.operands
                .push(PathSegment::Text(key.package().to_owned()));
            // A nested segment is a shared handle to the key's own child.
            for segment in filament_exact::RankedNode::segments(key) {
                let segment = match segment {
                    filament_exact::RankedSegment::Leaf { text, .. } => {
                        PathSegment::Text(text.to_owned())
                    }
                    filament_exact::RankedSegment::Child(nested) => {
                        PathSegment::Node(nested.clone())
                    }
                };
                self.operands.push(segment);
            }
        }
        fn leaf(&mut self, leaf: &LeafTerm) {
            match leaf {
                LeafTerm::Literal { ty, value } => {
                    self.node(ty);
                    let text = literal_operand_text(value, self.exact);
                    self.spelled(text);
                }
                LeafTerm::Reference { target } => self.node(target),
                LeafTerm::DependencyReference { node } => self.dependency(node),
            }
        }
        fn group(&mut self, group: &GroupTerm) {
            for member in &group.members {
                match member {
                    GroupMember::Leaf(leaf) => self.leaf(leaf),
                    GroupMember::Binding(binding) => {
                        self.text(&binding.name);
                        self.leaf(&binding.value);
                    }
                }
            }
        }
        fn member(&mut self, member: &MemberTerm) {
            // A pending stack, so a nested aggregate does not recurse: its
            // members are pushed in reverse and so are walked in order,
            // before the members that follow it.
            let mut pending = vec![member];
            while let Some(member) = pending.pop() {
                match member {
                    MemberTerm::Leaf(leaf) => self.leaf(leaf),
                    MemberTerm::Group(group) => self.group(group),
                    MemberTerm::Binding(binding) => {
                        self.text(&binding.name);
                        // A `let`'s binder is part of its identity, read or not.
                        if let Some(binder) = &binding.binder {
                            self.node(binder);
                        }
                        match &binding.value {
                            BindingValue::Leaf(leaf) => self.leaf(leaf),
                            BindingValue::Group(group) => self.group(group),
                            BindingValue::Tuple(tuple) => {
                                for member in &tuple.members {
                                    match member {
                                        TupleMember::Leaf(leaf) => self.leaf(leaf),
                                        TupleMember::Group(group) => self.group(group),
                                    }
                                }
                            }
                            BindingValue::Aggregate(aggregate) => {
                                pending.extend(aggregate.members.iter().rev());
                            }
                            BindingValue::ExecutionPoint(_) => {}
                        }
                    }
                }
            }
        }
    }
    let mut walk = Walk {
        exact,
        stop: None,
        seen_text: HashSet::new(),
        seen_nodes: HashSet::new(),
        operands: Vec::new(),
        keep_text_repeats: retains_bound_text(content),
        keep_repeats: matches!(content.node_tag, NodeTag::Expression | NodeTag::Temporal),
    };
    match &content.body {
        BodyTerm::Leaf(leaf) => walk.leaf(leaf),
        BodyTerm::Aggregate(aggregate) => {
            for member in &aggregate.members {
                walk.member(member);
            }
        }
        BodyTerm::Application(application) => {
            for argument in &application.arguments {
                walk.member(argument);
            }
            let operation = &application.operation;
            walk.text(operation.identity());
            match operation.member() {
                Some(Member::Fairness { target, .. }) => match target {
                    crate::value::member::FairnessTarget::Operation { declaration, name }
                    | crate::value::member::FairnessTarget::HybridTransition {
                        declaration,
                        name,
                    } => {
                        // The declaring node and member name retain the
                        // historical semantic key. The wire target kind
                        // distinguishes the checked union arm, while the
                        // typed node identity already distinguishes these
                        // declarations for interning.
                        walk.push(PathSegment::Node(declaration.clone()));
                        walk.text(name.as_str());
                    }
                    crate::value::member::FairnessTarget::ProtocolRoot { node } => {
                        walk.text("protocol_root");
                        walk.node(node);
                    }
                    crate::value::member::FairnessTarget::AttemptNode { node } => {
                        walk.text("attempt_node");
                        walk.push(PathSegment::Node(node.clone()));
                    }
                    crate::value::member::FairnessTarget::ParallelBranch { parallel, branch } => {
                        walk.text("parallel_branch");
                        walk.push(PathSegment::Node(parallel.clone()));
                        walk.text(branch.as_str());
                    }
                    crate::value::member::FairnessTarget::CompensationTemplate { node } => {
                        walk.text("compensation_template");
                        walk.push(PathSegment::Node(node.clone()));
                    }
                },
                // FSpec FR-498: an operator's interval is part of its
                // identity, so `always[0,2]` and `always[0,3]` are two nodes.
                Some(Member::TemporalInterval {
                    interval: Some(interval),
                }) => walk.text(&interval_spelling(*interval)),
                Some(Member::TimedInterval(timed)) => {
                    let spelling = timed_interval_spelling(timed, walk.exact);
                    walk.spelled(spelling);
                }
                // FSpec FR-322 "Named type arguments": the declaration is the
                // member's operand, and an alias follows it.
                Some(Member::TypeArgument { declaration, alias }) => {
                    walk.push(PathSegment::Node(declaration.clone()));
                    if let Some(alias) = alias {
                        walk.text(&alias.node);
                    }
                }
                // FSpec FR-322: a model member is named by its declaring node
                // and its name, and a history read's path holds both.
                Some(
                    Member::Operation { declaration, name } | Member::History { declaration, name },
                ) => {
                    walk.push(PathSegment::Node(declaration.clone()));
                    walk.text(name.as_str());
                }
                // FSpec FR-322 "Population link of a `reaches`": the end is
                // named by the relationship node and its role, and the
                // population follows when present. `destination_type` is no
                // operand: its node may be absent from the graph.
                Some(Member::RelationshipEnd {
                    declaration,
                    name,
                    destination_type: _,
                    population,
                }) => {
                    walk.push(PathSegment::Node(declaration.clone()));
                    walk.text(name.as_str());
                    if let Some(population) = population {
                        walk.push(PathSegment::Node(population.clone()));
                    }
                }
                Some(Member::Position {
                    declaration,
                    position,
                }) => {
                    walk.push(PathSegment::Node(declaration.clone()));
                    walk.text(&position.to_string());
                }
                Some(Member::Element { declaration }) => {
                    walk.push(PathSegment::Node(declaration.clone()));
                }
                Some(Member::StepIdentityComponent { name }) => walk.text(name.as_str()),
                // FSpec FR-322: an operator name is a string operand.
                Some(Member::ProfileOperator { operator }) => walk.text(operator.as_str()),
                // FSpec FR-322: a field member's operands are its declaring
                // node and its field name, so two fields are two nodes.
                Some(Member::Field {
                    declaration,
                    name,
                    explicit_deref,
                    population,
                }) => {
                    walk.push(PathSegment::Node(declaration.clone()));
                    walk.text(name.as_str());
                    // FR-322 read_form is a checked semantic distinction,
                    // so equal operands and result types must not alias its
                    // bare and explicit source forms under one node key.
                    if let Some(explicit_deref) = explicit_deref {
                        walk.text(if *explicit_deref {
                            "explicit_deref"
                        } else {
                            "bare"
                        });
                    }
                    // FSpec FR-322 "Population link of a `reaches`": the
                    // population is part of the path when present.
                    if let Some(population) = population {
                        walk.push(PathSegment::Node(population.clone()));
                    }
                }
                // A state clause's path is built by `derived_operands`, and an
                // unbounded temporal operator contributes no interval operand.
                Some(Member::StateClause { .. } | Member::TemporalInterval { interval: None })
                | None => {}
            }
            for law in operation.laws() {
                walk.text(&law.definition.identity);
            }
            walk.text(crate::check::node_key::wire_name(application.operator));
            walk.node(&application.result_type);
        }
        BodyTerm::Frame(_)
        | BodyTerm::Abstraction(_)
        | BodyTerm::Extension(_)
        | BodyTerm::ImplementationGuarantee(_)
        | BodyTerm::Composition(_)
        | BodyTerm::StepRead(_) => {}
    }
    // FSpec FR-772: a slot domain's path ends in the result type's operand
    // segment once, and its `semantic_type` is that same node.
    let names_result_type = matches!(
        &content.body,
        BodyTerm::Application(application)
            if application.operator == Operator::Slots
                && content.semantic_type.as_ref() == Some(&application.result_type)
    );
    if let Some(semantic_type) = &content.semantic_type {
        if !names_result_type {
            walk.node(semantic_type);
        }
    }
    match walk.stop {
        Some(stop) => Err(stop),
        None => Ok(walk.operands),
    }
}

/// An owned key equal to the one `view` borrows, admitted under `exact`'s
/// bounds. Each nested key open on the way down is a frame on a heap stack,
/// so the copy's call stack does not grow with the key's nesting depth.
#[cfg(test)]
fn owned_key(
    view: filament_exact::NodeKeyView<'_>,
    exact: super::exact_ops::Exact<'_>,
) -> Result<NodeKey, filament_exact::Stop> {
    use filament_exact::{NodeKeyView, NodePathIter, PathSegment, PathSegmentView};
    /// A key being copied: its view, its unread segments and the owned
    /// segments copied so far.
    struct Frame<'a> {
        view: NodeKeyView<'a>,
        segments: NodePathIter<'a>,
        path: Vec<PathSegment>,
    }
    fn open<'a>(
        view: NodeKeyView<'a>,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<Frame<'a>, filament_exact::Stop> {
        exact.bounds().poll()?;
        Ok(Frame {
            view,
            segments: view.path(),
            path: Vec::new(),
        })
    }
    let mut frames = Vec::new();
    let mut current = open(view, exact)?;
    loop {
        match current.segments.next() {
            Some(PathSegmentView::Text(text)) => {
                current.path.push(PathSegment::Text(text.to_owned()));
            }
            Some(PathSegmentView::Node(nested)) => {
                let nested = open(nested, exact)?;
                frames.push(std::mem::replace(&mut current, nested));
            }
            None => {
                let key = NodeKey::construct(
                    current.view.package().to_owned(),
                    std::mem::take(&mut current.path),
                    current.view.ordinal(),
                    exact.bounds(),
                    exact.storage(),
                )?;
                match frames.pop() {
                    Some(parent) => {
                        current = parent;
                        current.path.push(PathSegment::Node(key));
                    }
                    None => return Ok(key),
                }
            }
        }
    }
}

/// A literal's text as a path operand.
fn literal_operand_text(
    value: &LiteralValue,
    exact: super::exact_ops::Exact<'_>,
) -> Result<String, filament_exact::Stop> {
    Ok(match value {
        LiteralValue::Boolean(value) => value.to_string(),
        LiteralValue::Integer(value) => exact.text(value)?,
        LiteralValue::Count(value) => value.to_string(),
        LiteralValue::Rational(value) | LiteralValue::Quantity(value) => {
            // A whole rational reads as its integer, as the wire writes it.
            let text = exact.rational_text(value)?;
            text.strip_suffix("/1")
                .map_or_else(|| text.clone(), str::to_owned)
        }
        LiteralValue::ClockBound(value) => {
            super::node_key::quantity_spelling(value, exact.bounds(), exact.storage())?
        }
        LiteralValue::Decimal(text) => text.clone(),
        LiteralValue::Float32Bits(bits) => format!("{bits:08x}"),
        LiteralValue::Float64Bits(bits) => format!("{bits:016x}"),
        LiteralValue::Text(text)
        | LiteralValue::String(text)
        | LiteralValue::Reference(text)
        | LiteralValue::Enum(text) => text.clone(),
        LiteralValue::Uuid(value) => value.to_string(),
        LiteralValue::Timestamp(value) => value.to_string(),
        LiteralValue::Bytes(value) | LiteralValue::JsonObject(value) => value.clone(),
        LiteralValue::None => "none".to_owned(),
    })
}

/// The location of the `declaration` occurrence of the type declared as
/// `name`.
pub(crate) fn type_declaration(name: &str) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: name.to_owned(),
    })
}

/// The nodes `node` names: its semantic type and every node its body
/// references.
fn named_nodes(node: &SemanticNode) -> Vec<NodeKey> {
    let body = &node.content.body;
    let mut named: Vec<NodeKey> = node
        .content
        .semantic_type
        .as_ref()
        .and_then(NodeRef::admitted)
        .cloned()
        .into_iter()
        .collect();
    match body {
        BodyTerm::Application(application) => {
            named.extend(application.result_type.admitted().cloned());
        }
        BodyTerm::Frame(frame) => {
            named.extend(
                frame
                    .modifies
                    .iter()
                    .filter_map(|entry| entry.declaration().admitted().cloned()),
            );
            named.extend(
                frame
                    .creates
                    .iter()
                    .chain(&frame.deletes)
                    .filter_map(|node| node.admitted().cloned()),
            );
        }
        BodyTerm::Abstraction(term) => named.extend(term.targets().into_iter().flatten()),
        BodyTerm::ImplementationGuarantee(term) => {
            named.extend(term.targets().into_iter().flatten())
        }
        BodyTerm::Composition(term) => named.extend(term.targets().into_iter().flatten()),
        BodyTerm::Extension(term) => named.extend(term.targets().into_iter().flatten()),
        BodyTerm::StepRead(term) => {
            named.extend(term.target().and_then(NodeRef::admitted).cloned());
        }
        BodyTerm::Leaf(_) | BodyTerm::Aggregate(_) => {}
    }
    // A dependency's node is not a node of this graph.
    named.extend(body.leaves().into_iter().filter_map(LeafTerm::key));
    named
}

/// The nodes an anchor reaches from `node` (FR-096): the nodes it names,
/// and for an enum declaration its member nodes. A member names its
/// declaration and nothing names a member but an enum literal, yet a
/// declaration a function reaches (an enum-typed parameter) reaches each
/// member it declares: the members are part of the declaration (FR-092
/// rule 1), so each is placed with it whether or not a literal names it.
fn reached_nodes<'g>(
    node: &'g SemanticNode,
    members: &'g HashMap<NodeKey, Vec<NodeKey>>,
) -> impl Iterator<Item = NodeKey> + 'g {
    named_nodes(node)
        .into_iter()
        .chain(members.get(&node.key).into_iter().flatten().cloned())
}

/// Each enum declaration node's member nodes in `graph`.
fn enum_members(graph: &SemanticGraph) -> HashMap<NodeKey, Vec<NodeKey>> {
    let mut members: HashMap<NodeKey, Vec<NodeKey>> = HashMap::new();
    for node in graph.nodes.values() {
        if let (NodeTag::Value, "enum_value", Some(NodeRef::Admitted(declaration))) = (
            node.content.node_tag,
            node.content.semantic_form,
            &node.content.semantic_type,
        ) {
            members
                .entry(declaration.clone())
                .or_default()
                .push(node.key.clone());
        }
    }
    members
}

/// FR-096: for each node a declaration reaches ([`reached_nodes`]),
/// directly or through other nodes, the root of the least such declaration.
/// A `generated` occurrence of the node is placed there: the node has no
/// source position of its own, and IR requires a region for every
/// occurrence. A function body or measure, a state clause body or a
/// protocol attempt places first; a node none of those reaches is placed
/// at the least declared type name that reaches it (a declared record,
/// tuple or enum no function names, and the nodes only it names). A node
/// no declaration reaches has no entry.
#[implements("FR-096-AC-1", "FR-105-AC-21")]
fn enclosing_declarations(
    graph: &SemanticGraph,
    occurrences: &DeclarationOccurrences<Location>,
    selected_model_type_sites: &HashMap<NodeKey, Location>,
) -> HashMap<NodeKey, Location> {
    let members = enum_members(graph);
    // Only a function body or measure, a state clause body (FR-104), or a
    // protocol attempt's own declared name (FR-114: an operation named only
    // by an attempt has no clause to place its anchor-named nodes under,
    // SR-770 FND-002) resolves to a region (FR-096).
    let mut anchors = relax(
        graph,
        &members,
        roots(occurrences, |location| {
            matches!(
                location.origin,
                Origin::Body { .. }
                    | Origin::Measure { .. }
                    | Origin::StateClause { .. }
                    | Origin::ModelOperationClause { .. }
                    | Origin::ProtocolAttempt { .. }
            )
        }),
        &HashMap::new(),
    );
    // A declared type's `declaration` occurrence names its declared name
    // (FR-322), which the assembler located.
    let declared = roots(occurrences, |location| {
        matches!(location.origin, Origin::TypeDeclaration { .. }) && location.depth() == 0
    })
    .into_iter()
    .filter(|(key, _)| !anchors.contains_key(key))
    .collect();
    let declared = relax(graph, &members, declared, &anchors);
    anchors.extend(declared);
    // FR-093: a node that no body, measure, state clause, protocol attempt or
    // declared type name reaches, and that only a selected model's member
    // types reach, is placed at the least selection site (the model alias
    // span) of the member types that reach it.
    let selected: HashMap<NodeKey, Location> = selected_model_type_sites
        .iter()
        .filter(|(key, _)| !anchors.contains_key(*key))
        .map(|(key, at)| (key.clone(), at.clone()))
        .collect();
    let reached = relax(graph, &members, selected, &anchors);
    anchors.extend(reached);
    anchors
}

/// For each node with an occurrence `admits`, the least root of those
/// occurrences' declarations.
fn roots(
    occurrences: &DeclarationOccurrences<Location>,
    admits: impl Fn(&Location) -> bool,
) -> HashMap<NodeKey, Location> {
    let mut roots: HashMap<NodeKey, Location> = HashMap::new();
    for (key, _, location) in occurrences.iter_any_order() {
        if !admits(location) {
            continue;
        }
        let root = Location::root(location.origin.clone());
        match roots.entry(key) {
            hash_map::Entry::Vacant(entry) => {
                entry.insert(root);
            }
            hash_map::Entry::Occupied(mut entry) => {
                if root < *entry.get() {
                    entry.insert(root);
                }
            }
        }
    }
    roots
}

/// `roots` propagated along [`reached_nodes`], never into a node `placed`
/// already anchors: each node reached from a root, directly or through
/// other nodes, takes the least anchor of the roots that reach it, and a
/// root keeps its own anchor unless a lesser root reaches it.
///
/// The roots are visited in ascending anchor order and each node is
/// anchored and expanded once, by the first (least) root to reach it, so
/// this is linear in the reached nodes and edges up to the map lookups.
/// The walk is an explicit worklist: graph depth is unbounded.
fn relax(
    graph: &SemanticGraph,
    members: &HashMap<NodeKey, Vec<NodeKey>>,
    roots: HashMap<NodeKey, Location>,
    placed: &HashMap<NodeKey, Location>,
) -> HashMap<NodeKey, Location> {
    // Roots with equal anchors may go in either order: each node either
    // root reaches first takes that one anchor, so the result is the same.
    let mut ordered: Vec<(NodeKey, Location)> = roots.into_iter().collect();
    ordered.sort_by(|(_, left), (_, right)| left.cmp(right));
    let mut anchors: HashMap<NodeKey, Location> = HashMap::new();
    let mut work: Vec<NodeKey> = Vec::new();
    for (root, anchor) in ordered {
        // A lesser root already reached this one, and everything it reaches.
        let hash_map::Entry::Vacant(entry) = anchors.entry(root.clone()) else {
            continue;
        };
        entry.insert(anchor.clone());
        work.push(root);
        while let Some(key) = work.pop() {
            let Some(node) = graph.nodes.get(&key) else {
                continue;
            };
            for named in reached_nodes(node, members) {
                if placed.contains_key(&named) {
                    continue;
                }
                if let hash_map::Entry::Vacant(entry) = anchors.entry(named) {
                    work.push(entry.key().clone());
                    entry.insert(anchor.clone());
                }
            }
        }
    }
    anchors
}

/// The package root location a `generated` occurrence names when no
/// declaration reaches its node.
pub(crate) fn generated_location() -> Location {
    Location::root(Origin::Expression)
}

/// `node`, or the operand under its `pre` operators, which take their
/// operand's type node.
fn under_pre(mut node: CheckedNode<'_>) -> CheckedNode<'_> {
    while let NodeKind::Pre(operand) = node.kind() {
        node = node.at(*operand);
    }
    node
}

#[cfg(test)]
include!("lowering/scc_allocation_tests.rs");

/// The bare scalar form the model package types `node` at, where `node` reads
/// a floating model member.
fn float_member_scalar(scope: &Scope, node: CheckedNode<'_>) -> Option<&'static str> {
    if !matches!(node.kind(), NodeKind::Attribute { .. }) {
        return None;
    }
    match scope.facts.lowered_value_type(node) {
        ValueType::Float(float) => Some(match float.width() {
            filament_exact::IeeeWidth::Binary32 => "float32",
            filament_exact::IeeeWidth::Binary64 => "float64",
        }),
        _ => None,
    }
}

/// Whether `identity` is an integer operator whose integer literal operands
/// are inline literal terms: the FR-357 operators `add`, `sub`, `mul` and
/// `negate`, and the integer `eq` and `ne` of FR-358 step 6.
fn takes_inline_integer_literals(identity: &str) -> bool {
    matches!(
        identity,
        "filament.op.integer.add"
            | "filament.op.integer.sub"
            | "filament.op.integer.mul"
            | "filament.op.integer.negate"
            | "filament.op.integer.eq"
            | "filament.op.integer.ne"
    )
}

#[cfg(test)]
pub(crate) mod test_support;

#[cfg(test)]
mod recursion_debug_tests;
#[cfg(all(test, feature = "test-heavy"))]
mod tests;

/// FR-356-AC-9: the lowering walks over operands, member terms and map key
/// types keep the native stack constant, and agree with the recursive walks
/// they replaced.
#[cfg(test)]
mod stack_safe {
    use super::*;
    use crate::check::family::fixtures::{fixture_source, scope_with};
    use crate::check::test_exact::{exact, type_environment};
    use crate::small_stack::on_small_stack;
    use filament_checked::CheckedBody;
    use filament_exact::{MapType, PathSegment, Presence};
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    };
    use ix_trace_rs::trace;

    /// The recursive walk `next_operand` replaced, kept as the oracle.
    impl<'a> Lowering<'a> {
        fn next_operand_recursive<'n>(
            &mut self,
            mut frame: Box<OperandsFrame<'n>>,
            frames: &mut Vec<LowerFrame<'n>>,
        ) -> Result<LowerStep<'n>, SemanticCheckRefusal> {
            if let Some(operand) = frame.operands.get(frame.next) {
                frame.next += 1;
                let mut operand = frame.node.at(operand);
                // QSL-2178 retains a selected collection Index beneath a
                // PlaceReference so the definedness walk can prove that the
                // element exists. The emitted place identity still carries the
                // selector itself, not the indexed element value.
                if frame.next > 1 && matches!(frame.node.kind(), NodeKind::PlaceReference { .. }) {
                    if let NodeKind::Index { index, .. } = operand.kind() {
                        operand = frame.node.at(*index);
                    }
                }
                // FR-358, ADR-013 O-09: an integer literal operand of an FR-357
                // scalar operator or of an integer `eq`/`ne` is a literal term in
                // the application's argument, never a node of its own.
                if let Keyed::Application(_, operation) = &frame.keyed {
                    if takes_inline_integer_literals(&operation.identity) {
                        if let NodeKind::Literal(CheckedLiteral(Value::Integer(value))) =
                            operand.kind()
                        {
                            let term = self.copied_integer_literal(value, operand.location())?;
                            frame.terms.push(CapturedLeaf::atomic(term));
                            return self.next_operand_recursive(frame, frames);
                        }
                    }
                }
                let node = frame.node;
                if let NodeKind::IeeeNumericEquality(left, right) = node.kind() {
                    let other = if frame.next == 1 { right } else { left };
                    if let Some(term) =
                        self.member_compared_literal(node, operand, node.at(*other))?
                    {
                        self.retain_checked_node(operand, &term);
                        frame.terms.push(CapturedLeaf::atomic(term));
                        return self.next_operand_recursive(frame, frames);
                    }
                }
                frames.push(LowerFrame::Operands(frame));
                return Ok(LowerStep::Descend(operand));
            }
            let OperandsFrame {
                node, terms, keyed, ..
            } = *frame;
            match keyed {
                Keyed::Application(operator, operation) => {
                    let equality_producer = self.scope.facts.equality_producer(node);
                    let location = node.location();
                    let dispatch_operation = match node.kind() {
                        NodeKind::Dispatch { operation, .. } => Some(*operation),
                        _ => None,
                    };
                    let arguments = terms.into_iter().map(CapturedLeaf::member).collect();
                    let term = self.captured_application(node, operator, operation, arguments)?;
                    if let Some(data) = equality_producer {
                        let LeafTerm::Reference {
                            target: NodeRef::Admitted(key),
                        } = &term.term
                        else {
                            return Err(fault(location, KeyFault::UnresolvedDraft));
                        };
                        let identity =
                            self.equality_identity(node, key.clone(), location.clone(), &data)?;
                        let data = data_at_lowered_types(self.scope, node, &data, self.exact())
                            .map_err(stopped(location))?;
                        self.equality_producer_data
                            .insert((key.clone(), location.clone()), data);
                        self.equality_producer_identities
                            .insert((key.clone(), location.clone()), identity);
                    }
                    if let Some(operation_index) = dispatch_operation {
                        let LeafTerm::Reference {
                            target: NodeRef::Admitted(application),
                        } = &term.term
                        else {
                            return Err(fault(location, KeyFault::UnresolvedDraft));
                        };
                        let selected = self
                            .scope
                            .dispatch_operations()
                            .get(operation_index)
                            .ok_or_else(|| {
                                fault(
                                    location,
                                    KeyFault::DispatchOperationOutOfRange {
                                        index: operation_index,
                                    },
                                )
                            })?
                            .checked_copy(self.exact().bounds(), self.exact().storage())
                            .map_err(stopped(location))?;
                        let table = self
                            .dispatch_tables
                            .get(selected.table)
                            .cloned()
                            .ok_or_else(|| {
                                fault(
                                    location,
                                    KeyFault::DispatchTableOutOfRange {
                                        index: selected.table,
                                    },
                                )
                            })?;
                        let declaring_node =
                            self.object_node(selected.selected_operation_owner.clone(), location)?;
                        let context_node =
                            self.object_node(selected.receiver_type.clone(), location)?;
                        self.dispatch_producer_decisions.insert(
                            (application.clone(), location.clone()),
                            DispatchProducerDecision {
                                operation: selected,
                                table,
                                declaring_node,
                                context_node,
                            },
                        );
                    }
                    Ok(term)
                }
                Keyed::Value(form, semantic_type) => {
                    let children = terms.iter().filter_map(|term| term.edge).collect();
                    self.captured_value_node(
                        node,
                        form,
                        semantic_type,
                        BodyTerm::aggregate(
                            terms
                                .into_iter()
                                .map(|term| MemberTerm::Leaf(term.term))
                                .collect(),
                        ),
                        children,
                    )
                }
                Keyed::MapValue(semantic_type) => {
                    self.captured_map_value_node(node, semantic_type, terms)
                }
                Keyed::UnionValue {
                    semantic_type,
                    member,
                } => {
                    let children = terms.iter().filter_map(|term| term.edge).collect();
                    let payload = GroupTerm::new(
                        terms
                            .into_iter()
                            .map(|term| GroupMember::Leaf(term.term))
                            .collect(),
                    );
                    self.captured_value_node(
                        node,
                        "union_value",
                        semantic_type,
                        BodyTerm::aggregate(vec![MemberTerm::binding(
                            member,
                            BindingValue::Group(payload),
                        )]),
                        children,
                    )
                }
                Keyed::OptionValue(semantic_type) => {
                    let child = terms
                        .into_iter()
                        .next()
                        .ok_or_else(|| fault(node.location(), KeyFault::RecordSlotCount))?;
                    self.captured_value_node(
                        node,
                        "option_value",
                        semantic_type,
                        BodyTerm::aggregate(vec![MemberTerm::binding(
                            "value",
                            BindingValue::Leaf(child.term),
                        )]),
                        child.edge.into_iter().collect(),
                    )
                }
            }
            .map(LowerStep::Lowered)
        }
    }

    fn walked_operands_recursive(content: &NodeContent) -> Vec<filament_exact::PathSegment> {
        use filament_exact::{PathSegment, PathSegmentView};
        struct Walk {
            seen_text: HashSet<String>,
            seen_nodes: HashSet<NodeKey>,
            operands: Vec<PathSegment>,
            /// Whether a repeated text operand is kept: integer and decimal ranges
            /// retain each named bound even when its text equals another bound's,
            /// so only a repeated node is dropped.
            keep_text_repeats: bool,
            /// Whether every operand position is kept (a computation node).
            keep_repeats: bool,
        }
        impl Walk {
            fn push(&mut self, segment: PathSegment) {
                let repeatable = self.keep_repeats
                    || (self.keep_text_repeats && matches!(segment, PathSegment::Text(_)));
                let first_sight = match &segment {
                    PathSegment::Text(text) => self.seen_text.insert(text.clone()),
                    PathSegment::Node(key) => self.seen_nodes.insert(key.clone()),
                };
                if repeatable || first_sight {
                    self.operands.push(segment);
                }
            }
            fn text(&mut self, text: &str) {
                self.push(PathSegment::Text(text.to_owned()));
            }
            fn node(&mut self, node: &NodeRef) {
                if let NodeRef::Admitted(key) = node {
                    self.push(PathSegment::Node(key.clone()));
                }
            }
            /// A dependency's declaration is no node of this graph, so it is
            /// named by its package and declaration path, all strings (FSpec
            /// FR-322 "Operand index segments": an index segment names a node
            /// of the same graph).
            fn dependency(&mut self, node: &NodeRef) {
                let NodeRef::Admitted(key) = node else {
                    return;
                };
                if !self.keep_repeats && !self.seen_nodes.insert(key.clone()) {
                    return;
                }
                self.operands
                    .push(PathSegment::Text(key.package().to_owned()));
                for segment in key.view().path() {
                    self.operands.push(match segment {
                        PathSegmentView::Text(text) => PathSegment::Text(text.to_owned()),
                        PathSegmentView::Node(nested) => PathSegment::Node(
                            owned_key(nested, crate::check::test_exact::exact())
                                .expect("within the fixture limits"),
                        ),
                    });
                }
            }
            fn leaf(&mut self, leaf: &LeafTerm) {
                match leaf {
                    LeafTerm::Literal { ty, value } => {
                        self.node(ty);
                        self.text(
                            &literal_operand_text(value, crate::check::test_exact::exact())
                                .expect("within the fixture limits"),
                        );
                    }
                    LeafTerm::Reference { target } => self.node(target),
                    LeafTerm::DependencyReference { node } => self.dependency(node),
                }
            }
            fn group(&mut self, group: &GroupTerm) {
                for member in &group.members {
                    match member {
                        GroupMember::Leaf(leaf) => self.leaf(leaf),
                        GroupMember::Binding(binding) => {
                            self.text(&binding.name);
                            self.leaf(&binding.value);
                        }
                    }
                }
            }
            fn member(&mut self, member: &MemberTerm) {
                match member {
                    MemberTerm::Leaf(leaf) => self.leaf(leaf),
                    MemberTerm::Group(group) => self.group(group),
                    MemberTerm::Binding(binding) => {
                        self.text(&binding.name);
                        // A `let`'s binder is part of its identity, read or not.
                        if let Some(binder) = &binding.binder {
                            self.node(binder);
                        }
                        match &binding.value {
                            BindingValue::Leaf(leaf) => self.leaf(leaf),
                            BindingValue::Group(group) => self.group(group),
                            BindingValue::Tuple(tuple) => {
                                for member in &tuple.members {
                                    match member {
                                        TupleMember::Leaf(leaf) => self.leaf(leaf),
                                        TupleMember::Group(group) => self.group(group),
                                    }
                                }
                            }
                            BindingValue::Aggregate(aggregate) => {
                                for member in &aggregate.members {
                                    self.member(member);
                                }
                            }
                            BindingValue::ExecutionPoint(_) => {}
                        }
                    }
                }
            }
        }
        let mut walk = Walk {
            seen_text: HashSet::new(),
            seen_nodes: HashSet::new(),
            operands: Vec::new(),
            keep_text_repeats: retains_bound_text(content),
            keep_repeats: matches!(content.node_tag, NodeTag::Expression | NodeTag::Temporal),
        };
        match &content.body {
            BodyTerm::Leaf(leaf) => walk.leaf(leaf),
            BodyTerm::Aggregate(aggregate) => {
                for member in &aggregate.members {
                    walk.member(member);
                }
            }
            BodyTerm::Application(application) => {
                for argument in &application.arguments {
                    walk.member(argument);
                }
                let operation = &application.operation;
                walk.text(operation.identity());
                match operation.member() {
                    Some(Member::Fairness { target, .. }) => match target {
                        crate::value::member::FairnessTarget::Operation { declaration, name }
                        | crate::value::member::FairnessTarget::HybridTransition {
                            declaration,
                            name,
                        } => {
                            // The declaring node and member name retain the
                            // historical semantic key. The wire target kind
                            // distinguishes the checked union arm, while the
                            // typed node identity already distinguishes these
                            // declarations for interning.
                            walk.push(PathSegment::Node(declaration.clone()));
                            walk.text(name.as_str());
                        }
                        crate::value::member::FairnessTarget::ProtocolRoot { node } => {
                            walk.text("protocol_root");
                            walk.node(node);
                        }
                        crate::value::member::FairnessTarget::AttemptNode { node } => {
                            walk.text("attempt_node");
                            walk.push(PathSegment::Node(node.clone()));
                        }
                        crate::value::member::FairnessTarget::ParallelBranch {
                            parallel,
                            branch,
                        } => {
                            walk.text("parallel_branch");
                            walk.push(PathSegment::Node(parallel.clone()));
                            walk.text(branch.as_str());
                        }
                        crate::value::member::FairnessTarget::CompensationTemplate { node } => {
                            walk.text("compensation_template");
                            walk.push(PathSegment::Node(node.clone()));
                        }
                    },
                    // FSpec FR-498: an operator's interval is part of its
                    // identity, so `always[0,2]` and `always[0,3]` are two nodes.
                    Some(Member::TemporalInterval {
                        interval: Some(interval),
                    }) => walk.text(&interval_spelling(*interval)),
                    Some(Member::TimedInterval(timed)) => walk.text(
                        &timed_interval_spelling(timed, exact())
                            .expect("within the fixture limits"),
                    ),
                    // FSpec FR-322 "Named type arguments": the declaration is the
                    // member's operand, and an alias follows it.
                    Some(Member::TypeArgument { declaration, alias }) => {
                        walk.push(PathSegment::Node(declaration.clone()));
                        if let Some(alias) = alias {
                            walk.text(&alias.node);
                        }
                    }
                    // FSpec FR-322: a model member is named by its declaring node
                    // and its name, and a history read's path holds both.
                    Some(
                        Member::Operation { declaration, name }
                        | Member::History { declaration, name },
                    ) => {
                        walk.push(PathSegment::Node(declaration.clone()));
                        walk.text(name.as_str());
                    }
                    // FSpec FR-322 "Population link of a `reaches`": the end is
                    // named by the relationship node and its role, and the
                    // population follows when present. `destination_type` is no
                    // operand: its node may be absent from the graph.
                    Some(Member::RelationshipEnd {
                        declaration,
                        name,
                        destination_type: _,
                        population,
                    }) => {
                        walk.push(PathSegment::Node(declaration.clone()));
                        walk.text(name.as_str());
                        if let Some(population) = population {
                            walk.push(PathSegment::Node(population.clone()));
                        }
                    }
                    Some(Member::Position {
                        declaration,
                        position,
                    }) => {
                        walk.push(PathSegment::Node(declaration.clone()));
                        walk.text(&position.to_string());
                    }
                    Some(Member::Element { declaration }) => {
                        walk.push(PathSegment::Node(declaration.clone()));
                    }
                    Some(Member::StepIdentityComponent { name }) => walk.text(name.as_str()),
                    // FSpec FR-322: an operator name is a string operand.
                    Some(Member::ProfileOperator { operator }) => walk.text(operator.as_str()),
                    // FSpec FR-322: a field member's operands are its declaring
                    // node and its field name, so two fields are two nodes.
                    Some(Member::Field {
                        declaration,
                        name,
                        explicit_deref,
                        population,
                    }) => {
                        walk.push(PathSegment::Node(declaration.clone()));
                        walk.text(name.as_str());
                        // FR-322 read_form is a checked semantic distinction,
                        // so equal operands and result types must not alias its
                        // bare and explicit source forms under one node key.
                        if let Some(explicit_deref) = explicit_deref {
                            walk.text(if *explicit_deref {
                                "explicit_deref"
                            } else {
                                "bare"
                            });
                        }
                        // FSpec FR-322 "Population link of a `reaches`": the
                        // population is part of the path when present.
                        if let Some(population) = population {
                            walk.push(PathSegment::Node(population.clone()));
                        }
                    }
                    // A state clause's path is built by `derived_operands`, and an
                    // unbounded temporal operator contributes no interval operand.
                    Some(
                        Member::StateClause { .. } | Member::TemporalInterval { interval: None },
                    )
                    | None => {}
                }
                for law in operation.laws() {
                    walk.text(&law.definition.identity);
                }
                walk.text(crate::check::node_key::wire_name(application.operator));
                walk.node(&application.result_type);
            }
            BodyTerm::Frame(_)
            | BodyTerm::Abstraction(_)
            | BodyTerm::Extension(_)
            | BodyTerm::ImplementationGuarantee(_)
            | BodyTerm::Composition(_)
            | BodyTerm::StepRead(_) => {}
        }
        // FSpec FR-772: a slot domain's path ends in the result type's operand
        // segment once, and its `semantic_type` is that same node.
        let names_result_type = matches!(
            &content.body,
            BodyTerm::Application(application)
                if application.operator == Operator::Slots
                    && content.semantic_type.as_ref() == Some(&application.result_type)
        );
        if let Some(semantic_type) = &content.semantic_type {
            if !names_result_type {
                walk.node(semantic_type);
            }
        }
        walk.operands
    }

    fn timed_body_operands_recursive(body: &BodyTerm) -> Option<Vec<filament_exact::PathSegment>> {
        use filament_exact::PathSegment;

        fn leaf(term: &LeafTerm, out: &mut Vec<PathSegment>) -> Option<()> {
            match term {
                LeafTerm::Reference {
                    target: NodeRef::Admitted(key),
                } => crate::check::push_timed_reference(out, key),
                LeafTerm::Literal {
                    ty: NodeRef::Admitted(ty),
                    value,
                } => crate::check::push_timed_literal(
                    out,
                    ty,
                    &literal_operand_text(value, crate::check::test_exact::exact())
                        .expect("within the fixture limits"),
                ),
                _ => return None,
            }
            Some(())
        }
        fn group(term: &GroupTerm, out: &mut Vec<PathSegment>) -> Option<()> {
            for member in &term.members {
                match member {
                    GroupMember::Leaf(term) => leaf(term, out)?,
                    GroupMember::Binding(binding) => {
                        crate::check::push_timed_binding(out, &binding.name);
                        leaf(&binding.value, out)?;
                    }
                }
            }
            Some(())
        }
        fn aggregate(term: &AggregateTerm, out: &mut Vec<PathSegment>) -> Option<()> {
            for member in &term.members {
                match member {
                    MemberTerm::Leaf(term) => leaf(term, out)?,
                    MemberTerm::Group(term) => group(term, out)?,
                    MemberTerm::Binding(binding) => {
                        crate::check::push_timed_binding(out, &binding.name);
                        match &binding.value {
                            BindingValue::Leaf(term) => leaf(term, out)?,
                            BindingValue::Group(term) => group(term, out)?,
                            BindingValue::Aggregate(term) => aggregate(term, out)?,
                            BindingValue::Tuple(tuple) => {
                                for member in &tuple.members {
                                    match member {
                                        TupleMember::Leaf(term) => leaf(term, out)?,
                                        TupleMember::Group(term) => group(term, out)?,
                                    }
                                }
                            }
                            _ => return None,
                        }
                    }
                }
            }
            Some(())
        }
        let BodyTerm::Aggregate(term) = body else {
            return None;
        };
        let mut operands = Vec::new();
        aggregate(term, &mut operands)?;
        Some(operands)
    }

    /// Run `body` over a fresh lowering of `scope`.
    fn with_lowering<T>(scope: &Scope, body: impl FnOnce(&mut Lowering<'_>) -> T) -> T {
        let owner = SourceOwner::from(&fixture_source());
        let mut occurrences = DeclarationOccurrences::default();
        let mut exec = crate::check::stage_exec::StageExec::roomy();
        let mut lowering = Lowering::new_with_source_owners(
            scope,
            &owner,
            &std::collections::BTreeMap::new(),
            &[],
            &[],
            scope
                .types()
                .units()
                .checked_copy(exec.bounds(), exec.storage())
                .expect("within the fixture limits"),
            None,
            0,
            &mut occurrences,
            &mut exec,
            "fixture",
        );
        body(&mut lowering)
    }

    fn node_key(name: &str, ordinal: u64) -> NodeKey {
        crate::check::test_exact::node_key_of(
            "fixture",
            vec![PathSegment::Text(name.to_owned())],
            ordinal,
        )
        .expect("a structural fixture key")
    }

    // ---- next_operand

    #[derive(Debug, PartialEq)]
    enum Step {
        Descend(NodeId, usize, usize),
        Lowered(LeafTerm, Option<usize>),
        Refused(String),
    }

    /// `operands` are `1` (an integer literal, lowered inline), or `s` (a
    /// string literal, which has a node of its own).
    fn operand_body(operands: &str) -> (CheckedBody, Vec<NodeId>) {
        let nodes = vec![
            (
                NodeKind::Literal(CheckedLiteral(Value::Integer(Integer::from(1_i64)))),
                ValueType::Integer,
            ),
            (
                NodeKind::Literal(CheckedLiteral(
                    Value::string(
                        "s",
                        crate::check::test_exact::bounds(),
                        crate::check::test_exact::storage(),
                    )
                    .expect("within the fixture limits"),
                )),
                ValueType::String,
            ),
            (
                NodeKind::Literal(CheckedLiteral(Value::Integer(Integer::from(1_i64)))),
                ValueType::Integer,
            ),
        ];
        let ids = operands
            .chars()
            .map(|operand| CheckedBody::id_at(usize::from(operand == 's')))
            .collect();
        (CheckedBody::from_nodes(nodes), ids)
    }

    fn operand_step(
        lowering: &mut Lowering<'_>,
        body: &CheckedBody,
        ids: &[NodeId],
        recursive: bool,
    ) -> Step {
        let frame = Box::new(OperandsFrame {
            node: body.root(),
            operands: Operands::Each(ids),
            next: 0,
            terms: Vec::new(),
            keyed: Keyed::Application(
                Operator::Binary,
                Operation::plain("filament.op.integer.add"),
            ),
        });
        let mut frames = Vec::new();
        let step = if recursive {
            lowering.next_operand_recursive(frame, &mut frames)
        } else {
            lowering.next_operand(frame, &mut frames)
        };
        match step {
            Ok(LowerStep::Descend(node)) => {
                let Some(LowerFrame::Operands(frame)) = frames.pop() else {
                    panic!("a descent leaves its frame");
                };
                Step::Descend(node.id(), frame.next, frame.terms.len())
            }
            Ok(LowerStep::Lowered(leaf)) => Step::Lowered(leaf.term, leaf.edge),
            Err(refusal) => Step::Refused(format!("{refusal:?}")),
        }
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_next_operand_matches_recursive() {
        let scope = scope_with(TypeEnvironment::default(), Vec::new());
        let mut shapes = vec![String::new()];
        for length in 1..=4_usize {
            for bits in 0..(1_usize << length) {
                shapes.push(
                    (0..length)
                        .map(|at| if bits >> at & 1 == 1 { 's' } else { '1' })
                        .collect(),
                );
            }
        }
        let (mut inline, mut descended) = (0, 0);
        for shape in shapes {
            let (body, ids) = operand_body(&shape);
            let new = with_lowering(&scope, |lowering| {
                operand_step(lowering, &body, &ids, false)
            });
            let old = with_lowering(&scope, |lowering| operand_step(lowering, &body, &ids, true));
            assert_eq!(new, old, "{shape:?}");
            if matches!(new, Step::Descend(..)) {
                descended += 1;
            } else {
                inline += 1;
            }
        }
        assert!(inline >= 2 && descended >= 16, "{inline} {descended}");
    }

    /// `100,000` integer literal operands are lowered inline by one loop.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_next_operand_deep() {
        on_small_stack(|| {
            let scope = scope_with(TypeEnvironment::default(), Vec::new());
            let (body, _) = operand_body("");
            let ids = vec![CheckedBody::id_at(0); 100_000];
            let step = with_lowering(&scope, |lowering| {
                operand_step(lowering, &body, &ids, false)
            });
            assert!(!matches!(step, Step::Descend(..)), "{step:?}");
        });
    }

    // ---- member term walks

    /// Levels `0..depth`, each `[ref k, "b" = aggregate(next), ref t]` and
    /// at the bottom `[ref k]`; `group` adds a group member to each level and
    /// `dependency` ends the bottom with a dependency reference.
    fn nested(depth: usize, group: bool, dependency: bool) -> BodyTerm {
        let key = |level: usize, form: &str| node_key(&format!("{form}{}", level % 3), 0);
        let mut inner = vec![MemberTerm::reference(key(depth, "k"))];
        if dependency {
            inner.push(MemberTerm::Leaf(LeafTerm::DependencyReference {
                node: NodeRef::from(key(depth, "d")),
            }));
        }
        for level in (0..depth).rev() {
            let mut members = vec![MemberTerm::reference(key(level, "k"))];
            if group {
                members.push(MemberTerm::Group(GroupTerm::new(vec![GroupMember::Leaf(
                    LeafTerm::reference_node(NodeRef::from(key(level, "g"))),
                )])));
            }
            members.push(MemberTerm::binding(
                format!("b{}", level % 2),
                BindingValue::Aggregate(AggregateTerm::new(inner)),
            ));
            members.push(MemberTerm::reference(key(level, "t")));
            inner = members;
        }
        BodyTerm::aggregate(inner)
    }

    fn content(tag: NodeTag, body: BodyTerm) -> NodeContent {
        NodeContent {
            node_tag: tag,
            semantic_form: "fixture",
            semantic_type: None,
            declaration: None,
            owner: None,
            owner_model: None,
            body,
        }
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_walk_member_matches_recursive() {
        let mut compared = 0;
        for tag in [NodeTag::Expression, NodeTag::CompositeType] {
            for depth in 0..=7 {
                for (group, dependency) in [(false, false), (true, false), (true, true)] {
                    let content = content(tag, nested(depth, group, dependency));
                    assert_eq!(
                        walked_operands(&content, exact()).expect("within the fixture limits"),
                        walked_operands_recursive(&content),
                        "{depth} {group} {dependency}"
                    );
                    compared += 1;
                }
            }
        }
        assert_eq!(compared, 48);
    }

    /// A member `100,000` aggregates deep is walked in order by one loop.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_walk_member_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let content = content(NodeTag::Expression, nested(DEPTH, false, false));
            let operands = walked_operands(&content, exact()).expect("within the fixture limits");
            let node = |level: usize, form: &str| {
                PathSegment::Node(node_key(&format!("{form}{}", level % 3), 0))
            };
            let mut expected = Vec::new();
            for level in 0..DEPTH {
                expected.push(node(level, "k"));
                expected.push(PathSegment::Text(format!("b{}", level % 2)));
            }
            expected.push(node(DEPTH, "k"));
            for level in (0..DEPTH).rev() {
                expected.push(node(level, "t"));
            }
            assert_eq!(operands, expected);
        });
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_timed_aggregate_matches_recursive() {
        let (mut some, mut none) = (0, 0);
        for depth in 0..=7 {
            for (group, dependency) in [(false, false), (true, false), (false, true)] {
                let body = nested(depth, group, dependency);
                let new = timed_body_operands(&body, exact()).expect("within the fixture limits");
                assert_eq!(
                    new,
                    timed_body_operands_recursive(&body),
                    "{depth} {group} {dependency}"
                );
                if new.is_some() {
                    some += 1;
                } else {
                    none += 1;
                }
            }
        }
        assert!(some > 4 && none > 4, "{some} {none}");
    }

    /// A closed timed body `100,000` aggregates deep keys in body order.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_timed_aggregate_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let body = nested(DEPTH, false, false);
            let operands = timed_body_operands(&body, exact())
                .expect("within the fixture limits")
                .expect("the body is closed");
            let key = |level: usize, form: &str| node_key(&format!("{form}{}", level % 3), 0);
            let mut expected = Vec::new();
            for level in 0..DEPTH {
                crate::check::push_timed_reference(&mut expected, &key(level, "k"));
                crate::check::push_timed_binding(&mut expected, &format!("b{}", level % 2));
            }
            crate::check::push_timed_reference(&mut expected, &key(DEPTH, "k"));
            for level in (0..DEPTH).rev() {
                crate::check::push_timed_reference(&mut expected, &key(level, "t"));
            }
            assert_eq!(operands, expected);
        });
    }

    // ---- map key types

    fn map_of(key: ValueType, values: ValueType) -> ValueType {
        crate::check::test_exact::map_of(MapType::new(key, values, None).expect("a leaf key"))
    }

    fn record(level: usize, fields: Vec<FieldDeclaration>) -> CompositeDeclaration {
        CompositeDeclaration::new(
            node_key(&format!("r{level}"), 0),
            format!("R{level}"),
            CompositeShape::Record(fields),
        )
    }

    /// The type-node walk as it was before the map key was a frame of the
    /// loop (base 499f9b3ddc, verbatim but for the names): the oracle.
    impl<'a> Lowering<'a> {
        fn build_type_node_recursive<'v>(
            &mut self,
            value_type: &'v ValueType,
            location: &Location,
        ) -> Result<NodeRef, SemanticCheckRefusal>
        where
            'a: 'v,
        {
            let mut frames: Vec<TypeFrame<'v>> = Vec::new();
            let mut step = TypeStep::Descend(value_type);
            loop {
                step = match step {
                    TypeStep::Descend(value_type) => {
                        self.descend_recursive(value_type, location, &mut frames)?
                    }
                    TypeStep::Built(key) => match frames.pop() {
                        None => return Ok(key),
                        Some(TypeFrame::Option) => {
                            TypeStep::Built(self.option_type(key, location)?)
                        }
                        Some(TypeFrame::Collection(collection)) => {
                            TypeStep::Built(self.collection_type(collection, key, location)?)
                        }
                        Some(TypeFrame::Map(map, map_key)) => {
                            TypeStep::Built(self.map_type(map, map_key, key, location)?)
                        }
                        Some(TypeFrame::MapKey(_)) => unreachable!("the old walk has no key frame"),
                        Some(TypeFrame::Composite(mut composite)) => {
                            composite.accept(key);
                            self.advance(composite, location, &mut frames)?
                        }
                    },
                };
            }
        }

        /// Start `value_type`'s node: a type with no type inside it
        /// is built now; an `option`, a collection or a composite not yet built
        /// pushes its frame and descends into its first inner type.
        fn descend_recursive<'v>(
            &mut self,
            value_type: &'v ValueType,
            location: &Location,
            frames: &mut Vec<TypeFrame<'v>>,
        ) -> Result<TypeStep<'v>, SemanticCheckRefusal>
        where
            'a: 'v,
        {
            let key = match value_type {
                ValueType::Option(payload) => {
                    frames.push(TypeFrame::Option);
                    return Ok(TypeStep::Descend(payload));
                }
                ValueType::Collection(collection) => {
                    frames.push(TypeFrame::Collection(collection));
                    return Ok(TypeStep::Descend(collection.element()));
                }
                ValueType::Map(map) => {
                    // FSpec FR-322 "Derived type forms": the `key` binding is
                    // the node of the map's declared key type (FR-386), built
                    // before the value type. A key nests no type, so this
                    // builds one node and recurses no deeper.
                    // A String key, the only key a package map has (FR-357), is
                    // the bare Text scalar node: Contract IR reads a map row's
                    // key node as that scalar (FSpec FR-322).
                    let key = self.map_key_node_recursive(map.key(), location)?;
                    frames.push(TypeFrame::Map(map, key));
                    return Ok(TypeStep::Descend(map.values()));
                }
                ValueType::Composite(declaration) => {
                    return match self.open_composite(declaration.clone(), location)? {
                        OpenComposite::Built(key) => Ok(TypeStep::Built(key)),
                        OpenComposite::Open(composite) => self.advance(composite, location, frames),
                    };
                }
                ValueType::Boolean => self.scalar("boolean", location).map(NodeRef::from),
                ValueType::Integer => self.scalar("integer", location).map(NodeRef::from),
                ValueType::Int(interval) => {
                    let base = self.scalar("integer", location)?;
                    let min = self.copied_integer_literal(interval.lower(), location)?;
                    let max = self.copied_integer_literal(interval.upper(), location)?;
                    let node = self.bounded(
                        "integer_range",
                        base,
                        vec![("min", min), ("max", max)],
                        location,
                    )?;
                    let key = require_admitted(node.clone(), location)?;
                    let interval = interval
                        .checked_copy(self.exec.bounds(), self.exec.storage())
                        .map_err(stopped(location))?;
                    self.graph.integer_intervals.insert(interval, key);
                    Ok(node)
                }
                ValueType::Rational(domain) => {
                    let base = self.scalar("rational", location)?;
                    let numerator_min =
                        self.copied_integer_literal(domain.numerator().lower(), location)?;
                    let numerator_max =
                        self.copied_integer_literal(domain.numerator().upper(), location)?;
                    let denominator_min =
                        self.copied_integer_literal(domain.denominator().lower(), location)?;
                    let denominator_max =
                        self.copied_integer_literal(domain.denominator().upper(), location)?;
                    self.bounded(
                        "rational_range",
                        base,
                        vec![
                            ("numerator_min", numerator_min),
                            ("numerator_max", numerator_max),
                            ("denominator_min", denominator_min),
                            ("denominator_max", denominator_max),
                        ],
                        location,
                    )
                }
                ValueType::Decimal(decimal) => {
                    let base = self.scalar("decimal", location)?;
                    let coefficient_min = self.copied_integer_literal(decimal.lower(), location)?;
                    let coefficient_max = self.copied_integer_literal(decimal.upper(), location)?;
                    let scale_min = self
                        .integer_literal(Integer::from(u64::from(decimal.min_scale())), location)?;
                    let scale_max = self
                        .integer_literal(Integer::from(u64::from(decimal.max_scale())), location)?;
                    let rounding = self.text_literal(decimal.rounding().as_str(), location)?;
                    self.bounded(
                        "decimal_range",
                        base,
                        vec![
                            ("coefficient_min", coefficient_min),
                            ("coefficient_max", coefficient_max),
                            ("scale_min", scale_min),
                            ("scale_max", scale_max),
                            ("rounding", rounding),
                        ],
                        location,
                    )
                }
                ValueType::Float(float) => {
                    let form = match float.width() {
                        filament_exact::IeeeWidth::Binary32 => "float32",
                        filament_exact::IeeeWidth::Binary64 => "float64",
                    };
                    let base = self.scalar(form, location)?;
                    let rounding = self.text_literal(float.rounding().as_str(), location)?;
                    self.bounded(
                        "float_rounding",
                        base,
                        vec![("rounding", rounding)],
                        location,
                    )
                }
                ValueType::Text(text) => {
                    let base = self.scalar("text", location)?;
                    let min = self.integer_literal(Integer::from(text.min()), location)?;
                    let max = self.integer_literal(Integer::from(text.max()), location)?;
                    let profile = self.text_literal(text.profile().as_str(), location)?;
                    self.bounded(
                        "text_bounds",
                        base,
                        vec![("min", min), ("max", max), ("text_profile", profile)],
                        location,
                    )
                }
                ValueType::Enum(shape) => {
                    // FR-092 rule 1: an enum type is its FSpec nominal
                    // declaration node, `value::enumeration`'s key.
                    let scope: &'a Scope = self.scope;
                    if let Some(binding) = scope.enum_binding_of(shape) {
                        Ok(NodeRef::from(binding.declaration.key()))
                    } else if let Some(variant) = scope.variant_type_of(shape) {
                        // FR-360 item 12: a model variant type is its
                        // `model`/`variant_type` node.
                        self.variant_type_nodes(variant, location)
                            .map(NodeRef::from)
                    } else {
                        Err(refuse(
                            location,
                            CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
                        ))
                    }
                }
                ValueType::Quantity(unit) => self
                    .quantity_type(unit.clone(), location)
                    .map(NodeRef::from),
                ValueType::CarriedQuantity(carried) => self
                    .carried_quantity_type(carried, location)
                    .map(NodeRef::from),
                ValueType::BoundedQuantity(bounded) => self
                    .bounded_quantity_type(bounded, location)
                    .map(NodeRef::from),
                ValueType::Reference(target) => self
                    .reference_type(target.clone(), location)
                    .map(NodeRef::from),
                // FR-230-AC-71: the clock-place reference is its own native
                // scalar node, never a reference to an object type.
                ValueType::ClockReference => {
                    self.scalar("clock_reference", location).map(NodeRef::from)
                }
                // FR-094: a `Population<T>[N]` node is built from its binding's
                // resolved type form ([`Self::binder_type`]); the checked type
                // alone carries no `T`.
                ValueType::Population(_) => Err(fault(location, KeyFault::UntargetedPopulation)),
                // FR-056: the native String, UUID and Timestamp each a distinct
                // bare scalar node, as a record or event field carries them.
                ValueType::String => self.scalar("string", location).map(NodeRef::from),
                ValueType::Uuid => self.scalar("uuid", location).map(NodeRef::from),
                ValueType::Timestamp => self.scalar("timestamp", location).map(NodeRef::from),
                ValueType::Bytes => self.scalar("bytes", location).map(NodeRef::from),
                ValueType::JsonObject => self.scalar("json_object", location).map(NodeRef::from),
            }?;
            Ok(TypeStep::Built(key))
        }
        fn map_key_node_recursive<'v>(
            &mut self,
            key: &'v ValueType,
            location: &Location,
        ) -> Result<NodeRef, SemanticCheckRefusal>
        where
            'a: 'v,
        {
            match key {
                ValueType::String => Ok(NodeRef::from(self.scalar("text", location)?)),
                other => self.build_type_node_recursive(other, location),
            }
        }
    }

    /// The map's node as the old walk built it.
    fn map_node_recursive(
        lowering: &mut Lowering<'_>,
        whole: &ValueType,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let node = lowering.build_type_node_recursive(whole, location)?;
        require_admitted(node, location)
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_map_key_node_matches_recursive() {
        let point = node_key("r0", 0);
        let scope = scope_with(
            type_environment(
                [
                    record(
                        0,
                        vec![FieldDeclaration::new(
                            "x",
                            ValueType::Integer,
                            Presence::Required,
                        )],
                    ),
                    // `R1` holds a map keyed by `R0`, so a key that is a
                    // record nests a map whose key is a record: the arm the
                    // key frame serves.
                    record(
                        1,
                        vec![FieldDeclaration::new(
                            "m",
                            map_of(ValueType::Composite(point.clone()), ValueType::Integer),
                            Presence::Required,
                        )],
                    ),
                ],
                [],
            ),
            Vec::new(),
        );
        let keys = [
            ValueType::String,
            ValueType::Integer,
            ValueType::Boolean,
            ValueType::Composite(point),
            ValueType::Composite(node_key("r1", 0)),
        ];
        let values = [
            ValueType::Integer,
            ValueType::String,
            crate::check::test_exact::option_of(ValueType::Boolean),
            map_of(ValueType::String, ValueType::Integer),
            map_of(
                ValueType::Integer,
                map_of(ValueType::Boolean, ValueType::String),
            ),
        ];
        let location = generated_location();
        let mut built = std::collections::BTreeSet::new();
        for key in &keys {
            for value in &values {
                let whole = map_of(
                    crate::check::test_exact::copied(key),
                    crate::check::test_exact::copied(value),
                );
                let (new, old) = with_lowering(&scope, |lowering| {
                    let new = lowering.type_node(&whole, &location);
                    let old = map_node_recursive(lowering, &whole, &location);
                    (new, old)
                });
                assert_eq!(
                    new.as_ref()
                        .map(|key| exact().key_text(key).expect("within the fixture limits"))
                        .map_err(|e| format!("{e:?}")),
                    old.as_ref()
                        .map(|key| exact().key_text(key).expect("within the fixture limits"))
                        .map_err(|e| format!("{e:?}")),
                    "{whole:?}"
                );
                built.insert(
                    exact()
                        .key_text(&new.expect("the map keys"))
                        .expect("within the fixture limits"),
                );
            }
        }
        assert_eq!(built.len(), keys.len() * values.len());
    }

    /// A map whose key is a record holding a map keyed by a record, `100,000`
    /// records deep, builds its type node in one loop.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_map_key_node_deep() {
        const DEPTH: usize = 100_000;
        let mut records = vec![record(
            0,
            vec![FieldDeclaration::new(
                "x",
                ValueType::Integer,
                Presence::Required,
            )],
        )];
        for level in 1..=DEPTH {
            records.push(record(
                level,
                vec![FieldDeclaration::new(
                    "m",
                    map_of(
                        ValueType::Composite(node_key(&format!("r{}", level - 1), 0)),
                        ValueType::Integer,
                    ),
                    Presence::Required,
                )],
            ));
        }
        let types = type_environment(records, []);
        on_small_stack(move || {
            let scope = scope_with(types, Vec::new());
            let top = map_of(
                ValueType::Composite(node_key(&format!("r{DEPTH}"), 0)),
                ValueType::Integer,
            );
            let location = generated_location();
            with_lowering(&scope, |lowering| {
                lowering.type_node(&top, &location).expect("the map keys");
            });
        });
    }
}
