// SPDX-License-Identifier: AGPL-3.0-or-later
//! The typed, name-resolved expression tree that checking produces and the
//! evaluator runs.

use filament_checked::node::{
    Arithmetic, AuthoredBound, CaseArm, CheckedLiteral, NodeKind, RecordSlot,
};
use filament_exact::EffectiveId;
use filament_exact::{CollectionKind, Integer, IntegerInterval, NodeKey};
use filament_exact::{Value, ValueType};
use filament_semantic_value::declaration::EqualityOperand;
use filament_semantic_value::declaration::{EqualityOperator, EqualitySchedule};
use filament_semantic_value::enumeration::EnumMemberIndex;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::quantity::UnitTable;
use ix_trace_rs::implements;
use std::collections::BTreeSet;
use std::convert::Infallible;
use std::fmt;
use std::ops::ControlFlow;
use std::sync::Arc;

/// A local slot of one function frame or checked expression.
pub type Slot = usize;

/// The typed index of one node of a [`CheckedBody`]: its position there.
///
/// An id names a node of the body that minted it. Ids are positions, so
/// they stay valid in a clone of that body.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct NodeId(usize);

impl NodeId {
    /// The node's position in its body: the number of nodes stored before
    /// it.
    pub fn index(self) -> usize {
        self.0
    }
}

impl fmt::Debug for NodeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// One typed node: what it computes, with each operand named by its
/// [`NodeId`] in the same [`CheckedBody`].
///
/// Only `check` builds or edits a `Node`: its fields are private to `check`,
/// and every other layer reads a stored node through [`CheckedNode`]. A node
/// from outside `check` therefore always went through checking. Building
/// one from outside `check` does not compile:
/// ```compile_fail,E0451
/// use fsl_semantics::check::{Node, NodeId};
/// use filament_checked::NodeKind;
/// use filament_semantic_value::location::ExpressionLocation as Location;
/// fn forge(kind: NodeKind<NodeId>, location: Location) -> Node {
///     Node { kind, value_type: filament_exact::ValueType::Boolean, location }
/// }
/// ```
/// Its public name remains usable outside the checker:
/// ```no_run
/// use fsl_semantics::check::Node;
/// fn holds(node: Node) -> Node { node }
/// ```
/// Nor does retyping a clone of a checked node:
/// ```compile_fail,E0616
/// use fsl_semantics::check::Node;
/// fn retype(checked: &Node) -> Node {
///     let mut node = checked.clone();
///     node.value_type = filament_exact::ValueType::Boolean;
///     node
/// }
/// ```
/// A caller can name the same public type while retaining its checked fields:
/// ```no_run
/// use fsl_semantics::check::Node;
/// fn preserve(node: &mut Node) { let _ = node; }
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct Node {
    pub(in crate::check) kind: NodeKind<NodeId>,
    pub(in crate::check) value_type: ValueType,
    pub(in crate::check) location: Location,
    /// FSL producer facts that the equality checker selected, retained until
    /// lowering assigns the checked application its structural key.
    pub(in crate::check) equality_producer: Option<Box<EqualityProducerData>>,
    /// The authored bound of the population a field-edge `Reaches` walks,
    /// linked by the state-clause checker (FR-380 "Field-edge
    /// reachability"); `None` on every other node. `NodeKind::Reaches`
    /// has no population field of its own.
    pub(in crate::check) field_population: Option<Box<AuthoredBound>>,
    /// Equality operand context used to explain an unproved contextual
    /// integer range refusal.
    pub(in crate::check) equality_range_context: Option<EqualityRangeContext>,
    /// The type alias the source wrote as an aggregate's type argument,
    /// retained beside its structural checked type for canonical expression
    /// labels; `None` when the source wrote a structural or declared type.
    pub(in crate::check) type_argument: Option<crate::value::member::TypeArgumentAlias>,
    /// The annotation an annotated `let` writes, the type its binder is
    /// declared at; `None` on every other node and on an unannotated `let`.
    pub(in crate::check) binder_annotation: Option<ValueType>,
}

impl Node {
    pub(in crate::check) fn with_binder_annotation(
        mut self,
        annotation: Option<ValueType>,
    ) -> Self {
        self.binder_annotation = annotation;
        self
    }

    pub(in crate::check) fn with_type_argument(
        mut self,
        alias: Option<crate::value::member::TypeArgumentAlias>,
    ) -> Self {
        self.type_argument = alias;
        self
    }
}

/// The peer that supplied a bounded integer type to an equality operand.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct EqualityRangeContext {
    /// The bounded integer type supplied by the peer operand.
    pub(crate) expected: String,
    /// The peer operand's authored name.
    pub(crate) operand: String,
}

/// FSL's pre-wire equality facts, retained from typing through lowering.
/// This is deliberately not IR's checked-term-data wire representation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityProducerData {
    pub(crate) operator: EqualityOperator,
    pub(crate) schedule: EqualitySchedule,
    /// Operands as authored, including conversion source and target.
    pub(crate) authored_operands: [EqualityOperand; 2],
    /// Operands used for the stored equality schedule after explicit
    /// conversions have become their own typed nodes.
    pub(crate) compared_operands: [EqualityOperand; 2],
    /// Exact source and conversion-target type values retained per operand.
    pub(crate) operand_type_facts: Vec<EqualityOperandTypeFact>,
    /// The units resolved for this equality's source and comparison types.
    pub(crate) units: UnitTable,
    /// Exact operand type values paired to the UnitIds selected during typing.
    pub(crate) unit_type_facts: Vec<EqualityUnitTypeFact>,
    /// The compared enum's own filtered member index, or empty otherwise.
    pub(crate) enum_members: EnumMemberIndex,
}

/// Exact FSL identity witnesses retained for one typed equality occurrence.
/// The application key and occurrence come from lowering; quantity type keys
/// come from the checker's typed UnitIds, and nominal unit/dimension keys come
/// from the admitted UnitTable closure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityProducerIdentity {
    application: NodeKey,
    location: Location,
    unit_ids: Vec<filament_exact::UnitId>,
    text_plan_type_nodes: Vec<(usize, NodeKey)>,
    enum_member_facts: Vec<EqualityEnumMemberFact>,
    unit_facts: Vec<EqualityUnitIdentityFact>,
    operand_type_nodes: Vec<EqualityOperandTypeIdentity>,
}

/// Exact selected enum identities: source declaration, lowered declaration,
/// lowered member, case, ordinal, and ordering flag.
pub(crate) type EqualityEnumMemberFact = (NodeKey, NodeKey, NodeKey, Box<str>, usize, bool);

/// The role of a typed quantity operand within equality.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EqualityUnitOperandRole {
    /// The quantity type before an explicit conversion.
    Source,
    /// The quantity type selected as an explicit conversion target.
    ConversionTarget,
}

/// A direct checker-held pairing of an operand's UnitId and exact type value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityUnitTypeFact {
    /// Authored operand position in the equality.
    pub operand_position: usize,
    /// The operand's source or conversion-target role.
    pub role: EqualityUnitOperandRole,
    /// Exact quantity identity selected by typing.
    pub unit_id: filament_exact::UnitId,
    /// Exact checked type value from the typed operand.
    pub value_type: ValueType,
}

/// A typed source or conversion-target type fact for one equality operand.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityOperandTypeFact {
    /// Authored operand position in the equality.
    pub operand_position: usize,
    /// The operand's source or conversion-target role.
    pub role: EqualityUnitOperandRole,
    /// Exact checked type value from typing.
    pub value_type: ValueType,
}

/// A structural node paired to one typed operand role by lowering.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityOperandTypeIdentity {
    /// Authored operand position in the equality.
    pub operand_position: usize,
    /// The operand's source or conversion-target role.
    pub role: EqualityUnitOperandRole,
    /// Exact structural key of the type node.
    pub node: NodeKey,
}

/// The producer's exact dimension-declaration role for one resolved unit.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum EqualityDimensionRole {
    /// The dimension declared by a source unit.
    UnitDimension,
    /// A dimension declared by a unit on the conversion path.
    ConversionDimension,
    /// A normalized base dimension of a compound unit.
    CompoundBase,
    /// A base dimension reached from a declared dimension's ordered terms.
    BaseDimension,
}

/// One exact dimension declaration retained for a unit identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityDimensionIdentity {
    /// Unit whose checked quantity identity needs this dimension.
    pub unit_id: filament_exact::UnitId,
    /// Exact structural key of the declaration.
    pub node: NodeKey,
    /// The fact's role in this unit's identity closure.
    pub role: EqualityDimensionRole,
    /// Stable order within the retained unit closure.
    pub ordinal: usize,
}

/// One ordered direct term of a nominal dimension used by a unit identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityDimensionTermIdentity {
    /// Unit whose checked quantity identity needs this term.
    pub unit_id: filament_exact::UnitId,
    /// Exact structural key of the dimension declaration containing the term.
    pub declaration: NodeKey,
    /// Position in that declaration's ordered term list.
    pub ordinal: usize,
    /// Exact structural key of the base dimension.
    pub base: NodeKey,
    /// The authored exponent retained by semantic checking.
    pub exponent: Integer,
}

/// One ordered target edge on a declared unit's exact conversion path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityConversionEdgeIdentity {
    /// Unit whose conversion path contains this edge.
    pub unit_id: filament_exact::UnitId,
    /// Exact structural key of this edge's source unit.
    pub source: NodeKey,
    /// Position on the source unit's ordered conversion path.
    pub ordinal: usize,
    /// Exact structural key of the edge's target unit.
    pub target: NodeKey,
}

/// Per-unit identity closure retained by the equality checker.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityUnitIdentityFact {
    /// The exact checked UnitId this fact closure belongs to.
    pub unit_id: filament_exact::UnitId,
    /// Exact type node paired to this UnitId by the equality checker.
    pub structural_node: NodeKey,
    /// Original operand position for this unit/type pairing.
    pub operand_position: usize,
    /// Source or conversion-target role for the pairing.
    pub operand_role: EqualityUnitOperandRole,
    /// Dimension declarations selected for this unit.
    pub dimensions: Vec<EqualityDimensionIdentity>,
    /// Ordered direct terms of selected dimension declarations.
    pub dimension_terms: Vec<EqualityDimensionTermIdentity>,
    /// Ordered conversion path edges selected for this unit.
    pub conversion_edges: Vec<EqualityConversionEdgeIdentity>,
}

/// Type-related identity facts retained for an equality occurrence.
pub(crate) struct EqualityTypeIdentityFacts {
    text_plan_type_nodes: Vec<(usize, NodeKey)>,
    enum_member_facts: Vec<EqualityEnumMemberFact>,
    unit_facts: Vec<EqualityUnitIdentityFact>,
    operand_type_nodes: Vec<EqualityOperandTypeIdentity>,
}

impl EqualityTypeIdentityFacts {
    pub(crate) fn new(
        text_plan_type_nodes: Vec<(usize, NodeKey)>,
        enum_member_facts: Vec<EqualityEnumMemberFact>,
        unit_facts: Vec<EqualityUnitIdentityFact>,
        operand_type_nodes: Vec<EqualityOperandTypeIdentity>,
    ) -> Self {
        Self {
            text_plan_type_nodes,
            enum_member_facts,
            unit_facts,
            operand_type_nodes,
        }
    }
}

impl EqualityProducerIdentity {
    pub(crate) fn new(
        application: NodeKey,
        location: Location,
        unit_ids: Vec<filament_exact::UnitId>,
        type_identity_facts: EqualityTypeIdentityFacts,
    ) -> Self {
        let EqualityTypeIdentityFacts {
            text_plan_type_nodes,
            enum_member_facts,
            unit_facts,
            operand_type_nodes,
        } = type_identity_facts;
        Self {
            application,
            location,
            unit_ids,
            text_plan_type_nodes,
            enum_member_facts,
            unit_facts,
            operand_type_nodes,
        }
    }

    /// The exact checked application node selected by FSL lowering.
    pub fn application(&self) -> &NodeKey {
        &self.application
    }

    /// The authored occurrence paired with the application node.
    pub fn location(&self) -> &Location {
        &self.location
    }

    /// Follow the canonical occurrence name assigned to a checked expression.
    #[implements("FR-1048-AC-1", "FR-1048-AC-8")]
    pub(in crate::check) fn relocate(&mut self, relocate: impl Fn(&Location) -> Option<Location>) {
        if let Some(location) = relocate(&self.location) {
            self.location = location;
        }
    }

    /// Source and compound unit identities retained by the equality checker.
    pub fn unit_ids(&self) -> &[filament_exact::UnitId] {
        &self.unit_ids
    }

    /// Exact Text/Plan comparison type keys by authored operand position.
    pub fn text_plan_type_nodes(&self) -> &[(usize, NodeKey)] {
        &self.text_plan_type_nodes
    }

    /// Exact filtered enum declaration/member facts used by this equality.
    pub fn enum_member_facts(&self) -> &[EqualityEnumMemberFact] {
        &self.enum_member_facts
    }

    /// Per-UnitId dimension and ordered conversion identity facts.
    pub fn unit_facts(&self) -> &[EqualityUnitIdentityFact] {
        &self.unit_facts
    }

    /// Exact source and conversion-target operand type nodes.
    pub fn operand_type_nodes(&self) -> &[EqualityOperandTypeIdentity] {
        &self.operand_type_nodes
    }
}

impl EqualityProducerData {
    /// The operator selected during typing.
    pub fn operator(&self) -> EqualityOperator {
        self.operator
    }

    /// The schedule selected during typing.
    pub fn schedule(&self) -> EqualitySchedule {
        self.schedule
    }

    /// The operands as authored, including conversion source and target.
    pub fn authored_operands(&self) -> &[EqualityOperand; 2] {
        &self.authored_operands
    }

    /// The operands used by the stored equality after explicit conversions.
    pub fn compared_operands(&self) -> &[EqualityOperand; 2] {
        &self.compared_operands
    }

    /// Units resolved while checking this equality.
    pub fn units(&self) -> &UnitTable {
        &self.units
    }

    /// Exact quantity UnitId/type/operand-role joins retained during typing.
    pub fn unit_type_facts(&self) -> &[EqualityUnitTypeFact] {
        &self.unit_type_facts
    }

    /// Exact source and conversion-target type values for each operand.
    pub fn operand_type_facts(&self) -> &[EqualityOperandTypeFact] {
        &self.operand_type_facts
    }

    /// The filtered enum-member index used by this equality, empty unless its
    /// schedule is `Enum`.
    pub fn enum_members(&self) -> &EnumMemberIndex {
        &self.enum_members
    }
}

impl Node {
    /// What the node computes.
    pub fn kind(&self) -> &NodeKind<NodeId> {
        &self.kind
    }

    /// The node's checked static type.
    pub fn value_type(&self) -> &ValueType {
        &self.value_type
    }

    /// The node's source location.
    pub fn location(&self) -> &Location {
        &self.location
    }
}

/// One checked expression: an arena of [`Node`]s, each stored after its
/// operands, with the root last (ADR-030 D-4.3, FR-258).
///
/// Operands are named by [`NodeId`], so `Clone`, `PartialEq`, `Debug` and
/// `Drop` run over one flat vector and never recurse, however deep the
/// expression. Only `check` builds one. A node no path from the root
/// reaches is never read.
///
/// Code outside `check` can name the checked body but cannot forge one:
/// ```compile_fail,E0451
/// use fsl_semantics::CheckedBody;
/// let forged = CheckedBody { data: todo!(), identity: todo!() };
/// ```
/// Its public name remains usable:
/// ```no_run
/// use fsl_semantics::CheckedBody;
/// fn holds(body: CheckedBody) -> CheckedBody { body }
/// ```
#[derive(Clone)]
pub struct CheckedBody {
    /// Keep the arena and its derived evaluator view together without growing the
    /// inline bodies embedded in other checked IR values.
    data: Box<CheckedBodyData>,
    identity: Arc<()>,
}

#[derive(Clone)]
struct CheckedBodyData {
    /// Never empty: the root is the last node.
    nodes: Vec<Node>,
    /// Integer nodes whose lowered type must widen to Integer.
    lowered_integer: Vec<bool>,
    /// The source-free node arena used by evaluator consumers. Node indices
    /// are identical to `nodes`, while source-bearing facts stay here.
    evaluator_view: Arc<filament_checked::CheckedBody>,
}

impl fmt::Debug for CheckedBody {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("CheckedBody")
            .field("nodes", &self.data.nodes)
            .finish()
    }
}

impl PartialEq for CheckedBody {
    fn eq(&self, other: &Self) -> bool {
        self.data.nodes == other.data.nodes
    }
}

impl CheckedBody {
    fn new(nodes: Vec<Node>) -> Self {
        let evaluator_view = Arc::new(Self::project_evaluator_view(&nodes));
        Self {
            data: Box::new(CheckedBodyData {
                lowered_integer: lowered_integer_types(&nodes),
                nodes,
                evaluator_view,
            }),
            identity: Arc::default(),
        }
    }

    /// A malformed checked-state fixture for producer tests, never shipped.
    #[cfg(any(test, feature = "test-support"))]
    pub fn fixture(
        operands: Vec<ValueType>,
        kind: impl FnOnce(&[NodeId]) -> NodeKind<NodeId>,
        result: ValueType,
    ) -> Self {
        let ids: Vec<_> = (0..operands.len()).map(NodeId).collect();
        let mut nodes: Vec<_> = operands
            .into_iter()
            .map(|value_type| Node {
                kind: NodeKind::Literal(CheckedLiteral(Value::Boolean(true))),
                value_type,
                location: Location::root(
                    filament_semantic_value::location::ExpressionOwner::Expression,
                ),
                equality_producer: None,
                field_population: None,
                equality_range_context: None,
                type_argument: None,
                binder_annotation: None,
            })
            .collect();
        nodes.push(Node {
            kind: kind(&ids),
            value_type: result,
            location: Location::root(
                filament_semantic_value::location::ExpressionOwner::Expression,
            ),
            equality_producer: None,
            field_population: None,
            equality_range_context: None,
            type_argument: None,
            binder_annotation: None,
        });
        Self::new(nodes)
    }

    /// The fixture's root typed binder, for a root `seq`.
    #[cfg(any(test, feature = "test-support"))]
    pub fn with_root_binder_annotation(mut self, annotation: ValueType) -> Self {
        if let Some(root) = self.data.nodes.last_mut() {
            root.binder_annotation = Some(annotation);
        }
        self
    }

    /// Link the reachability `id`, over a relationship end or a field edge,
    /// to the authored bound of the population it walks (FR-380). A node
    /// that is no such reachability is left as it is.
    pub(in crate::check) fn link_populations(
        &mut self,
        linked: impl IntoIterator<Item = (NodeId, AuthoredBound)>,
    ) {
        let mut changed = false;
        for (id, bound) in linked {
            let Some(node) = self.data.nodes.get_mut(id.0) else {
                continue;
            };
            changed |= match &mut node.kind {
                NodeKind::ReachesEnd { population, .. } => {
                    *population = Some(bound);
                    true
                }
                NodeKind::Reaches { .. } => {
                    node.field_population = Some(Box::new(bound));
                    true
                }
                _ => false,
            };
        }
        if changed {
            self.data.evaluator_view = Arc::new(Self::project_evaluator_view(&self.data.nodes));
        }
    }

    /// A body of `nodes`, each stored after the nodes it names, the last the
    /// root, for evaluator tests of node kinds no checked package can hold
    /// yet. A node names an operand by the [`NodeId`] of its position in
    /// `nodes`, so a test builds operands first. Never shipped.
    #[cfg(any(test, feature = "test-support"))]
    pub fn from_nodes(nodes: Vec<(NodeKind<NodeId>, ValueType)>) -> Self {
        assert!(!nodes.is_empty(), "a body holds its root");
        let nodes = nodes
            .into_iter()
            .map(|(kind, value_type)| Node {
                kind,
                value_type,
                location: Location::root(
                    filament_semantic_value::location::ExpressionOwner::Expression,
                ),
                equality_producer: None,
                field_population: None,
                equality_range_context: None,
                type_argument: None,
                binder_annotation: None,
            })
            .collect::<Vec<_>>();
        Self::new(nodes)
    }

    /// Cut the body back to the node `root` and the nodes stored before it,
    /// making `root` the root: a test's hand-built body, without the context
    /// around `root` that discharged its obligations. Never shipped.
    #[cfg(any(test, feature = "test-support"))]
    pub(in crate::check) fn cut_back_to(&mut self, root: NodeId) {
        self.data.nodes.truncate(root.0 + 1);
        self.data.lowered_integer.truncate(root.0 + 1);
        self.data.evaluator_view = Arc::new(Self::project_evaluator_view(&self.data.nodes));
    }

    /// Process-local ownership, preserved by exact body clones. This token
    /// never participates in a structural graph identity.
    pub(in crate::check) fn identity(&self) -> &Arc<()> {
        &self.identity
    }

    /// The id of the node at `index` of [`Self::from_nodes`]'s input.
    #[cfg(any(test, feature = "test-support"))]
    pub fn id_at(index: usize) -> NodeId {
        NodeId(index)
    }

    /// Replace the location of every node for which `relocate` returns a new
    /// one.
    pub(in crate::check) fn relocate(&mut self, relocate: impl Fn(&Location) -> Option<Location>) {
        for node in &mut self.data.nodes {
            if let Some(moved) = relocate(&node.location) {
                node.location = moved;
            }
        }
        self.data.evaluator_view = Arc::new(Self::project_evaluator_view(&self.data.nodes));
    }

    /// The root node.
    pub fn root(&self) -> CheckedNode<'_> {
        CheckedNode {
            body: self,
            id: NodeId(self.data.nodes.len().saturating_sub(1)),
        }
    }

    /// The node `id` names.
    ///
    /// # Panics
    ///
    /// When `id` is from another body and past this one's last node.
    pub fn node(&self, id: NodeId) -> CheckedNode<'_> {
        assert!(
            id.0 < self.data.nodes.len(),
            "{id:?} names no node of this body"
        );
        CheckedNode { body: self, id }
    }

    /// How many nodes the body stores.
    pub fn len(&self) -> usize {
        self.data.nodes.len()
    }

    /// Visit the original locations of this body's complete native arena.
    /// Admission precedes iterator acquisition and every next node; no node,
    /// location, path or child list is copied. Evaluator views preserve these
    /// same arena positions and native locations.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn try_for_each_location_with_work<'a, E>(
        &'a self,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        visit: &mut impl FnMut(&'a Location) -> Result<(), E>,
    ) -> Result<(), E> {
        work(1)?;
        let mut nodes = self.data.nodes.iter();
        loop {
            work(1)?;
            let Some(node) = nodes.next() else {
                break;
            };
            visit(&node.location)?;
        }
        Ok(())
    }

    /// Visit the actual native evaluator-view nodes in their original arena
    /// order. That view owns independently cloned scalar/text metadata as
    /// well as shared native payloads; equal source nodes do not identify it.
    /// No arena, node, datum, descriptor or child list is copied here.
    ///
    /// # Errors
    /// Original caller error before iterator acquisition/each next, unchanged.
    #[implements("FR-226-AC-13")]
    pub fn try_for_each_evaluator_node_with_work<'a, E>(
        &'a self,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        visit: &mut impl FnMut(filament_checked::CheckedNode<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        work(1)?;
        let mut nodes = self.data.nodes.iter().enumerate();
        loop {
            work(1)?;
            let Some((index, _)) = nodes.next() else {
                return Ok(());
            };
            visit(
                CheckedNode {
                    body: self,
                    id: NodeId(index),
                }
                .evaluator_node(),
            )?;
        }
    }

    /// Whether the body stores no node: never, since it holds its root.
    pub fn is_empty(&self) -> bool {
        self.data.nodes.is_empty()
    }

    /// The evaluator-readable operation arena in `filament_checked`,
    /// mapping each child index while leaving this source-bearing body intact.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> &filament_checked::CheckedBody {
        self.data.evaluator_view.as_ref()
    }

    fn project_evaluator_view(nodes: &[Node]) -> filament_checked::CheckedBody {
        let nodes = nodes
            .iter()
            .map(|node| {
                let kind = node
                    .kind
                    .map_ref(
                        |id| filament_checked::construct::node_id(id.index()),
                        |literal| &literal.0,
                    )
                    .map_ref(
                        |id| *id,
                        |value| filament_checked::node::CheckedLiteral((**value).clone()),
                    );
                filament_checked::construct::node(
                    kind,
                    node.value_type.clone(),
                    node.location.clone(),
                )
            })
            .collect();
        filament_checked::construct::checked_body(
            filament_checked::construct::body_identity(),
            nodes,
        )
        .expect("a checked body contains its root node")
    }

    /// Whether a node of the body reads the local slot `slot`: for a slot
    /// below the body's parameter count, whether it reads that parameter.
    pub fn reads_local(&self, slot: Slot) -> bool {
        self.data
            .nodes
            .iter()
            .any(|node| matches!(node.kind, NodeKind::Local(read) if read == slot))
    }

    /// The evaluation frame this body needs when its first `bound` slots
    /// are its parameters: `bound`, or one past the highest slot a node of
    /// the body reads or binds, whichever is larger.
    pub fn frame_slots(&self, bound: usize) -> usize {
        self.data
            .nodes
            .iter()
            .flat_map(|node| match &node.kind {
                NodeKind::Local(slot) | NodeKind::Let { slot, .. } => vec![*slot],
                NodeKind::Query { slot, .. } | NodeKind::Seq { slot, .. } => vec![*slot],
                NodeKind::Fold {
                    accumulator,
                    binder,
                    ..
                } => vec![*accumulator, *binder],
                // Every other kind reads and binds no local slot.
                _ => Vec::new(),
            })
            .map(|slot| slot.saturating_add(1))
            .fold(bound, usize::max)
    }
}

/// The nodes one typing pass builds, each pushed once a node naming it as
/// an operand is built, so each is stored after its operands.
#[derive(Debug, Default)]
pub(in crate::check) struct BodyBuilder {
    nodes: Vec<Node>,
}

impl BodyBuilder {
    /// Store `node` after every node pushed so far, and return its id.
    pub(in crate::check) fn push(&mut self, node: Node) -> NodeId {
        self.nodes.push(node);
        NodeId(self.nodes.len() - 1)
    }

    /// The pushed node `id` names, when it names one.
    pub(in crate::check) fn get(&self, id: NodeId) -> Option<&Node> {
        self.nodes.get(id.0)
    }

    /// The body whose root is the node last pushed.
    pub(in crate::check) fn finish_pushed(self) -> CheckedBody {
        CheckedBody::new(self.nodes)
    }

    /// The body whose root is `root`, stored after every pushed node.
    pub(in crate::check) fn finish(mut self, root: Node) -> CheckedBody {
        self.nodes.push(root);
        CheckedBody::new(self.nodes)
    }
}

/// A node of a [`CheckedBody`] together with the body it lives in, so its
/// operands can be reached.
#[derive(Clone, Copy)]
pub struct CheckedNode<'a> {
    body: &'a CheckedBody,
    id: NodeId,
}

/// An allocation-free, double-ended iterator over a checked node's operands.
pub struct CheckedChildren<'a> {
    body: &'a CheckedBody,
    ids: NodeChildIds<'a, NodeId>,
}

impl<'a> Iterator for CheckedChildren<'a> {
    type Item = CheckedNode<'a>;

    #[implements("NFR-141-AC-6")]
    fn next(&mut self) -> Option<Self::Item> {
        self.ids.next().map(|id| self.body.node(id))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.ids.size_hint()
    }
}

impl DoubleEndedIterator for CheckedChildren<'_> {
    #[implements("NFR-141-AC-6")]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.ids.next_back().map(|id| self.body.node(id))
    }
}

impl ExactSizeIterator for CheckedChildren<'_> {}

impl std::iter::FusedIterator for CheckedChildren<'_> {}

/// Allocation-free operand identifiers for a checked node kind.
pub struct NodeChildIds<'a, C> {
    prefix: std::array::IntoIter<Option<C>, 3>,
    tail: NodeChildTail<'a, C>,
    remaining: usize,
}

impl<'a, C: Copy> NodeChildIds<'a, C> {
    /// Iterate the direct operands of `kind` in evaluation order.
    #[implements("NFR-141-AC-6")]
    pub fn new<L>(kind: &'a NodeKind<C, L>) -> Self {
        use NodeKind::*;

        match kind {
            Literal(_)
            | ReferenceLiteral { .. }
            | Local(_)
            | ProtocolReference { .. }
            | StepRead { .. }
            | PopulationObjects { .. }
            | NamedPopulation { .. } => Self::with_children([None; 3], NodeChildTail::Empty),
            Seq {
                low, high, body, ..
            } => Self::with_children([Some(*low), Some(*high), Some(*body)], NodeChildTail::Empty),
            Coerce(operand, _)
            | Negate(operand)
            | QuantityNegate(operand)
            | Not(operand)
            | Field { operand, .. }
            | Attribute {
                reference: operand, ..
            }
            | History {
                reference: operand, ..
            }
            | Navigate {
                reference: operand, ..
            }
            | Present(operand)
            | PlacePresence {
                reference: operand, ..
            }
            | SlotPresence {
                reference: operand, ..
            }
            | Value(operand)
            | OptionSome(operand)
            | ConvertCollection { operand, .. }
            | ConvertScalar(_, operand)
            | ConvertText(_, operand)
            | IeeeToRational(operand, _)
            | RationalNegate(operand, _)
            | DecimalNegate(operand, _)
            | ConvertDecimal(operand, _)
            | Flatten(operand)
            | Size(operand)
            | BytesLength(operand)
            | DropFirst(operand)
            | Pre(operand)
            | TupleProject { operand, .. }
            | StepIdentityProject { operand, .. }
            | IeeeSquareRoot(_, operand) => {
                Self::with_children([Some(*operand), None, None], NodeChildTail::Empty)
            }
            PlaceReference {
                reference, slots, ..
            } => Self::with_children([Some(*reference), None, None], NodeChildTail::nodes(slots)),
            Let { value, body, .. } => {
                Self::with_children([Some(*value), Some(*body), None], NodeChildTail::Empty)
            }
            If {
                condition,
                then,
                otherwise,
            } => Self::with_children(
                [Some(*condition), Some(*then), Some(*otherwise)],
                NodeChildTail::Empty,
            ),
            Arithmetic(_, left, right)
            | IntegerDivision { left, right, .. }
            | Divide { left, right, .. }
            | Rational { left, right, .. }
            | Decimal { left, right, .. }
            | Ieee(_, _, left, right)
            | Quantity(_, left, right)
            | QuantityScale {
                quantity: left,
                factor: right,
            }
            | QuantityScaleDiv {
                quantity: left,
                factor: right,
            }
            | Index {
                collection: left,
                index: right,
                ..
            }
            | QuantityPower(left, right)
            | Order(_, _, left, right)
            | Equality(_, _, left, right)
            | IeeeNumericEquality(left, right)
            | IeeeTotalOrder(_, left, right)
            | IeeeBitIdentical(left, right)
            | BytesConcat(left, right)
            | Connective(_, _, left, right)
            | Contains(left, right)
            | RemoveOne(left, right)
            | Reaches {
                source: left,
                target: right,
                ..
            }
            | ReachesEnd {
                source: left,
                target: right,
                ..
            } => Self::with_children([Some(*left), Some(*right), None], NodeChildTail::Empty),
            IeeeFloat32Fma(_, first, second, third) | IeeeFloat64Fma(_, first, second, third) => {
                Self::with_children(
                    [Some(*first), Some(*second), Some(*third)],
                    NodeChildTail::Empty,
                )
            }
            Call { arguments, .. }
            | ImportedCall { arguments, .. }
            | Tuple { arguments, .. }
            | UnionValue { arguments, .. }
            | Collection {
                elements: arguments,
                ..
            } => Self::with_children([None; 3], NodeChildTail::nodes(arguments)),
            Map { entries, .. } => {
                Self::with_children([None; 3], NodeChildTail::map_entries(entries))
            }
            Record { slots, .. } => {
                Self::with_children([None; 3], NodeChildTail::record_slots(slots))
            }
            Query { source, body, .. } => {
                Self::with_children([Some(*source), Some(*body), None], NodeChildTail::Empty)
            }
            Fold {
                source,
                step,
                identity,
                ..
            } => Self::with_children(
                [Some(*source), *identity, Some(*step)],
                NodeChildTail::Empty,
            ),
            AllInstances { population } => {
                Self::with_children([Some(*population), None, None], NodeChildTail::Empty)
            }
            Case {
                scrutinee, arms, ..
            } => Self::with_children(
                [Some(*scrutinee), None, None],
                NodeChildTail::case_arms(arms),
            ),
            Lookup {
                population,
                reference,
                ..
            } => Self::with_children(
                [Some(*population), Some(*reference), None],
                NodeChildTail::Empty,
            ),
            Dispatch {
                receiver,
                arguments,
                ..
            } => Self::with_children(
                [Some(*receiver), None, None],
                NodeChildTail::nodes(arguments),
            ),
            #[cfg(seam_probe)]
            __SeamProbe => unreachable!("never constructed outside the probe build"),
        }
    }

    fn with_children(prefix: [Option<C>; 3], tail: NodeChildTail<'a, C>) -> Self {
        let prefix_len = prefix.iter().flatten().count();
        let remaining = prefix_len + tail.len();
        Self {
            prefix: prefix.into_iter(),
            tail,
            remaining,
        }
    }
}

impl<C: Copy> Iterator for NodeChildIds<'_, C> {
    type Item = C;

    #[implements("NFR-141-AC-6")]
    fn next(&mut self) -> Option<Self::Item> {
        if let Some(child) = self.prefix.by_ref().flatten().next() {
            self.remaining -= 1;
            return Some(child);
        }
        self.tail.next().inspect(|_| self.remaining -= 1)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<C: Copy> DoubleEndedIterator for NodeChildIds<'_, C> {
    #[implements("NFR-141-AC-6")]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.tail
            .next_back()
            .or_else(|| self.prefix.by_ref().rev().flatten().next())
            .inspect(|_| self.remaining -= 1)
    }
}

impl<C: Copy> ExactSizeIterator for NodeChildIds<'_, C> {}

impl<C: Copy> std::iter::FusedIterator for NodeChildIds<'_, C> {}

enum NodeChildTail<'a, C> {
    Empty,
    Nodes(std::slice::Iter<'a, C>),
    MapEntries {
        entries: &'a [(C, C)],
        front: usize,
        back: usize,
    },
    RecordSlots {
        slots: std::slice::Iter<'a, RecordSlot<C>>,
        remaining: usize,
    },
    CaseArms(std::slice::Iter<'a, CaseArm<C>>),
}

impl<'a, C: Copy> NodeChildTail<'a, C> {
    fn nodes(children: &'a [C]) -> Self {
        Self::Nodes(children.iter())
    }

    fn map_entries(entries: &'a [(C, C)]) -> Self {
        Self::MapEntries {
            entries,
            front: 0,
            back: entries.len() * 2,
        }
    }

    fn record_slots(slots: &'a [RecordSlot<C>]) -> Self {
        let remaining = slots
            .iter()
            .filter(|slot| matches!(slot, RecordSlot::Present(_)))
            .count();
        Self::RecordSlots {
            slots: slots.iter(),
            remaining,
        }
    }

    fn case_arms(arms: &'a [CaseArm<C>]) -> Self {
        Self::CaseArms(arms.iter())
    }

    fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::Nodes(children) => children.len(),
            Self::MapEntries { front, back, .. } => back - front,
            Self::RecordSlots { remaining, .. } => *remaining,
            Self::CaseArms(arms) => arms.len(),
        }
    }
}

impl<C: Copy> Iterator for NodeChildTail<'_, C> {
    type Item = C;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Empty => None,
            Self::Nodes(children) => children.next().copied(),
            Self::MapEntries {
                entries,
                front,
                back,
            } => {
                if front == back {
                    return None;
                }
                let index = *front;
                *front += 1;
                let (key, value) = entries[index / 2];
                Some(if index % 2 == 0 { key } else { value })
            }
            Self::RecordSlots { slots, remaining } => loop {
                match slots.next()? {
                    RecordSlot::Present(child) => {
                        *remaining -= 1;
                        return Some(*child);
                    }
                    RecordSlot::Absent | RecordSlot::Null => {}
                }
            },
            Self::CaseArms(arms) => arms.next().map(|arm| arm.body),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.len();
        (remaining, Some(remaining))
    }
}

impl<C: Copy> DoubleEndedIterator for NodeChildTail<'_, C> {
    fn next_back(&mut self) -> Option<Self::Item> {
        match self {
            Self::Empty => None,
            Self::Nodes(children) => children.next_back().copied(),
            Self::MapEntries {
                entries,
                front,
                back,
            } => {
                if front == back {
                    return None;
                }
                *back -= 1;
                let index = *back;
                let (key, value) = entries[index / 2];
                Some(if index % 2 == 0 { key } else { value })
            }
            Self::RecordSlots { slots, remaining } => loop {
                match slots.next_back()? {
                    RecordSlot::Present(child) => {
                        *remaining -= 1;
                        return Some(*child);
                    }
                    RecordSlot::Absent | RecordSlot::Null => {}
                }
            },
            Self::CaseArms(arms) => arms.next_back().map(|arm| arm.body),
        }
    }
}

impl<C: Copy> ExactSizeIterator for NodeChildTail<'_, C> {}

impl<C: Copy> std::iter::FusedIterator for NodeChildTail<'_, C> {}

impl<'a> CheckedNode<'a> {
    /// The node itself.
    fn node(self) -> &'a Node {
        &self.body.data.nodes[self.id.0]
    }

    /// This node's id in its body.
    pub fn id(self) -> NodeId {
        self.id
    }

    /// The provider node at the same arena index as this FSL source node.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_node(self) -> filament_checked::CheckedNode<'a> {
        self.body
            .evaluator_view()
            .node(filament_checked::construct::node_id(self.id.index()))
    }

    /// The body this node lives in.
    pub fn body(self) -> &'a CheckedBody {
        self.body
    }

    /// What the node computes.
    pub fn kind(self) -> &'a NodeKind<NodeId> {
        &self.node().kind
    }

    /// The node's checked static type.
    pub fn value_type(self) -> &'a ValueType {
        &self.node().value_type
    }

    /// The type alias the source wrote as an aggregate's type argument.
    pub fn type_argument(self) -> Option<&'a crate::value::member::TypeArgumentAlias> {
        self.node().type_argument.as_ref()
    }

    /// The type an annotated `let` declares its binder at.
    pub fn binder_annotation(self) -> Option<&'a ValueType> {
        self.node().binder_annotation.as_ref()
    }

    /// FR-495's lowered integer type, including division-bound locals and
    /// the hull of a control node's yielded leaves.
    pub(crate) fn lowered_value_type(self) -> std::borrow::Cow<'a, ValueType> {
        if self.body.data.lowered_integer[self.id.0] {
            std::borrow::Cow::Owned(ValueType::Integer)
        } else {
            std::borrow::Cow::Borrowed(self.value_type())
        }
    }

    /// The node's source location.
    pub fn location(self) -> &'a Location {
        &self.node().location
    }

    pub(crate) fn equality_range_context(self) -> Option<&'a EqualityRangeContext> {
        self.node().equality_range_context.as_ref()
    }

    /// The authored bound a field-edge `Reaches` is linked to (FR-380).
    pub(crate) fn field_population(self) -> Option<&'a AuthoredBound> {
        self.node().field_population.as_deref()
    }

    /// The FSL producer facts for a checked equality, if typing selected any.
    pub(crate) fn equality_producer(self) -> Option<&'a EqualityProducerData> {
        self.node().equality_producer.as_deref()
    }

    /// The node `id` names in this node's body.
    ///
    /// # Panics
    ///
    /// When `id` is from another body and past this one's last node.
    pub fn at(self, id: NodeId) -> CheckedNode<'a> {
        self.body.node(id)
    }

    /// Direct operands in evaluation order.
    pub fn children(self) -> Vec<CheckedNode<'a>> {
        self.children_iter().collect()
    }

    /// Direct operands in evaluation order, without allocating a list.
    #[implements("NFR-141-AC-6")]
    pub fn children_iter(self) -> CheckedChildren<'a> {
        CheckedChildren {
            body: self.body,
            ids: NodeChildIds::new(self.kind()),
        }
    }

    /// Visit direct operands in evaluation order without allocating a list.
    ///
    /// # Errors
    /// The visitor's first refusal, before any later operand is visited.
    pub fn try_for_each_child<E>(
        self,
        child: &mut impl FnMut(CheckedNode<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        try_for_each_node_child(self.kind(), &mut |id| child(self.at(id)))
    }

    /// Every node of the tree under this one in pre-order, without host
    /// recursion.
    #[implements("NFR-141-AC-6")]
    pub(crate) fn descendants(self) -> Vec<CheckedNode<'a>> {
        struct Collect<'n> {
            visited: Vec<CheckedNode<'n>>,
        }
        impl<'n> filament_walk::Walk for Collect<'n> {
            type Node = CheckedNode<'n>;
            type Frame = ();
            type Stop = Infallible;

            fn enter(
                &mut self,
                node: CheckedNode<'n>,
                children: &mut filament_walk::Children<'_, CheckedNode<'n>>,
            ) -> ControlFlow<Infallible, ()> {
                self.visited.push(node);
                children.extend(node.children_iter());
                ControlFlow::Continue(())
            }

            fn exit(&mut self, (): ()) -> ControlFlow<Infallible> {
                ControlFlow::Continue(())
            }
        }
        let mut collect = Collect {
            visited: Vec::new(),
        };
        let ControlFlow::Continue(()) = filament_walk::walk(&mut collect, self);
        collect.visited
    }

    /// Every `convert` loss in pre-order.
    pub(crate) fn losses(self) -> Vec<CollectionLoss> {
        self.descendants()
            .into_iter()
            .filter_map(|node| match node.kind() {
                NodeKind::ConvertCollection { target, operand } => {
                    match node.at(*operand).value_type() {
                        ValueType::Collection(source) => Some(CollectionLoss {
                            location: node.location().clone(),
                            discarded: CollectionProperty::discarded(source.kind(), target.kind()),
                        }),
                        _ => None,
                    }
                }
                _ => None,
            })
            .collect()
    }

    /// Every `deref(r).f` location, whose target existence is a runtime input
    /// requirement.
    pub(crate) fn dereferences(self) -> Vec<Location> {
        self.descendants()
            .into_iter()
            .filter(|node| matches!(node.kind(), NodeKind::Attribute { .. }))
            .map(|node| node.location().clone())
            .collect()
    }

    /// Every function index a `NodeKind::Call` in this subtree names, in
    /// pre-order: the callees whose keys this subtree's own key hashes
    /// (FR-093 `Call` row).
    pub(crate) fn callees(self) -> Vec<usize> {
        self.descendants()
            .into_iter()
            .filter_map(|node| match node.kind() {
                NodeKind::Call { function, .. } => Some(*function),
                _ => None,
            })
            .collect()
    }

    /// Every protocol declaration index a `NodeKind::StepRead` in this
    /// subtree reads (FSpec FR-828).
    pub(crate) fn step_read_protocols(self) -> Vec<usize> {
        self.descendants()
            .into_iter()
            .filter_map(|node| match node.kind() {
                NodeKind::StepRead { protocol, .. } => Some(*protocol),
                _ => None,
            })
            .collect()
    }

    /// Every protocol declaration index a `NodeKind::ProtocolReference` in
    /// this subtree names, in pre-order: the protocols whose clause keys this
    /// subtree's own key hashes.
    pub(crate) fn protocol_references(self) -> Vec<usize> {
        self.descendants()
            .into_iter()
            .filter_map(|node| match node.kind() {
                NodeKind::ProtocolReference { protocol } | NodeKind::StepRead { protocol, .. } => {
                    Some(*protocol)
                }
                _ => None,
            })
            .collect()
    }
}

impl fmt::Debug for CheckedNode<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CheckedNode")
            .field("id", &self.id)
            .field("node", self.node())
            .finish()
    }
}
/// A collection property a kind conversion can discard.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CollectionProperty {
    /// `order`.
    Order,
    /// `uniqueness`.
    Uniqueness,
    /// `multiplicity`.
    Multiplicity,
}

impl CollectionProperty {
    /// The property spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Order => "order",
            Self::Uniqueness => "uniqueness",
            Self::Multiplicity => "multiplicity",
        }
    }

    fn of(kind: CollectionKind) -> &'static [Self] {
        match kind {
            CollectionKind::Sequence => &[Self::Order, Self::Multiplicity],
            CollectionKind::Set => &[Self::Uniqueness],
            CollectionKind::Bag => &[Self::Multiplicity],
            CollectionKind::OrderedSet => &[Self::Order, Self::Uniqueness],
        }
    }

    /// The static FR-145 loss of converting `source` to `target`, in the
    /// order `order`, `uniqueness`, `multiplicity`.
    pub(crate) fn discarded(source: CollectionKind, target: CollectionKind) -> Vec<Self> {
        let kept = Self::of(target);
        let mut discarded: Vec<Self> = Self::of(source)
            .iter()
            .copied()
            .filter(|property| !kept.contains(property))
            .collect();
        discarded.sort();
        discarded
    }
}

/// `CollectionLoss { discarded }` of one `convert` in the checked expression.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct CollectionLoss {
    /// The `convert` expression.
    pub location: Location,
    /// The discarded properties in the order `order`, `uniqueness`,
    /// `multiplicity`.
    pub discarded: Vec<CollectionProperty>,
}

/// One [`DispatchTable`] entry (FR-151): a linked candidate's own function
/// indices in the same checked package.
#[derive(Clone, Debug)]
pub struct DispatchCandidate {
    /// The candidate operation body's index in the package's function list.
    pub body: usize,
    /// The candidate's effective precondition's index, when it, or a
    /// redefinition ancestor it disjoins with, declares one. This is the
    /// *runtime*-evaluated function: Boolean absorption (`true ∨ X = true`)
    /// means an absent own clause makes this `None` even when an ancestor
    /// still contributes a clause, so this alone underclaims the FR-146
    /// call-graph edges (TC-196 D08) — see
    /// [`precondition_clauses`](Self::precondition_clauses) for those.
    pub precondition: Option<usize>,
    /// Every authored (non-absent) precondition clause function index
    /// reachable from this candidate's own precondition or any redefinition
    /// ancestor's effective precondition, regardless of runtime
    /// short-circuiting: the full static FR-146 dispatch call-graph edge set
    /// FR-151 requires ("an edge... to every precondition clause of every
    /// candidate's effective precondition, which the call evaluates").
    pub precondition_clauses: Vec<usize>,
}

/// One FR-151 dispatch table, checked and ready for the evaluator: the
/// receiver's most-specific runtime type mapped to its linked candidate, plus
/// the table's own distinct-candidate count for `dispatch.select`'s charge
/// (`value-accounting.md`: `c` is "the number of linked candidates of the
/// called effective operation"). Built by the caller (the `crate::model`
/// bridge) before checking, from `crate::model::dispatch::link_dispatch`'s
/// own `DeclarationKey`-keyed table translated into this package's own function
/// indices; the checker only threads it through unchanged.
#[derive(Clone, Debug)]
pub struct DispatchTable {
    /// Keyed by the receiver type's effective identity (ADR-013 O-05), the
    /// type component a runtime `Reference<T>` value carries.
    entries: Vec<(EffectiveId, DispatchCandidate)>,
    candidate_count: u64,
}

/// The linked dispatch decision retained for one checked call occurrence.
#[derive(Clone, Debug)]
pub struct DispatchProducerDecision {
    /// The exact checked operation selector used by this call.
    pub operation: super::DispatchOperation,
    /// The linked candidate sequence selected by that operation.
    pub table: DispatchTable,
    /// The selected operation owner's model node.
    pub declaring_node: NodeKey,
    /// The static receiver context's model node.
    pub context_node: NodeKey,
}

impl DispatchTable {
    /// Build a table from its linked entries and total candidate count.
    pub fn new(entries: Vec<(EffectiveId, DispatchCandidate)>, candidate_count: u64) -> Self {
        Self {
            entries,
            candidate_count,
        }
    }

    /// The linked candidate for the receiver's most-specific runtime type.
    pub fn linked_for(&self, subtype: &EffectiveId) -> Option<&DispatchCandidate> {
        self.entries
            .iter()
            .find(|(key, _)| key == subtype)
            .map(|(_, candidate)| candidate)
    }

    /// The table's own distinct-candidate count, for `dispatch.select`.
    pub fn candidate_count(&self) -> u64 {
        self.candidate_count
    }

    /// Every entry, in the order this table carries them.
    pub fn entries(&self) -> &[(EffectiveId, DispatchCandidate)] {
        &self.entries
    }

    /// Every distinct function index this table can reach: every entry's
    /// body and every clause in its full static effective-precondition
    /// ancestry, deduplicated, ascending. These are the FR-146 dispatch
    /// call-graph edges a dispatched call through this table contributes,
    /// from every candidate, not only the one a particular receiver's
    /// runtime type would select, and regardless of runtime short-circuiting
    /// (TC-196 D08: both candidates' static ancestries reach a cycle even
    /// though one candidate's runtime-evaluated precondition is absent).
    pub(crate) fn callees(&self) -> BTreeSet<usize> {
        let mut callees = BTreeSet::new();
        for (_, candidate) in &self.entries {
            callees.insert(candidate.body);
            callees.extend(candidate.precondition_clauses.iter().copied());
        }
        callees
    }
}
/// The inclusive range of an integer: its lower and upper bound.
pub(crate) type IntegerRange = (Integer, Integer);

/// The static range of the integer a node computes (FR-139; FSpec FR-376's
/// "declared bounds" of a `seq` bound or a `sum` summand): the interval of an
/// `Int[..]` node, the value of a literal, and the interval arithmetic of
/// `+`, `-`, `*` and negation over those. `None` when a node on the way has
/// no static range. `node` names the operands of `root`.
///
/// The walk keeps its pending nodes on a heap stack, so no depth of checked
/// expression is a limit (ADR-030 D-1).
pub(crate) fn static_integer_range<'n>(
    root: (&'n NodeKind<NodeId>, &'n ValueType),
    node: &dyn Fn(NodeId) -> Option<(&'n NodeKind<NodeId>, &'n ValueType)>,
) -> Option<IntegerRange> {
    enum Work<'n> {
        Enter((&'n NodeKind<NodeId>, &'n ValueType)),
        Exit(&'n NodeKind<NodeId>),
    }
    let mut work = vec![Work::Enter(root)];
    let mut ranges: Vec<(Integer, Integer)> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Work::Enter((kind, value_type)) => {
                if let ValueType::Int(interval) = value_type {
                    ranges.push((interval.lower().clone(), interval.upper().clone()));
                    continue;
                }
                match kind {
                    NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => {
                        ranges.push((value.clone(), value.clone()));
                    }
                    NodeKind::Arithmetic(_, left, right) => {
                        work.push(Work::Exit(kind));
                        work.push(Work::Enter(node(*right)?));
                        work.push(Work::Enter(node(*left)?));
                    }
                    NodeKind::Negate(operand) => {
                        work.push(Work::Exit(kind));
                        work.push(Work::Enter(node(*operand)?));
                    }
                    // Either branch: the range spans both.
                    NodeKind::If {
                        then, otherwise, ..
                    } => {
                        work.push(Work::Exit(kind));
                        work.push(Work::Enter(node(*otherwise)?));
                        work.push(Work::Enter(node(*then)?));
                    }
                    _ => return None,
                }
            }
            Work::Exit(NodeKind::Negate(_)) => {
                let (lower, upper) = ranges.pop()?;
                ranges.push((upper.neg(), lower.neg()));
            }
            Work::Exit(NodeKind::If { .. }) => {
                let (otherwise_lower, otherwise_upper) = ranges.pop()?;
                let (then_lower, then_upper) = ranges.pop()?;
                ranges.push((
                    then_lower.min(otherwise_lower),
                    then_upper.max(otherwise_upper),
                ));
            }
            Work::Exit(NodeKind::Arithmetic(operator, _, _)) => {
                let (right_lower, right_upper) = ranges.pop()?;
                let (left_lower, left_upper) = ranges.pop()?;
                ranges.push(match operator {
                    Arithmetic::Add => (left_lower.add(&right_lower), left_upper.add(&right_upper)),
                    Arithmetic::Subtract => {
                        (left_lower.sub(&right_upper), left_upper.sub(&right_lower))
                    }
                    Arithmetic::Multiply => {
                        let products = [
                            left_lower.mul(&right_lower),
                            left_lower.mul(&right_upper),
                            left_upper.mul(&right_lower),
                            left_upper.mul(&right_upper),
                        ];
                        let lowest = products.iter().min()?.clone();
                        let highest = products.iter().max()?.clone();
                        (lowest, highest)
                    }
                });
            }
            Work::Exit(_) => return None,
        }
    }
    let range = ranges.pop()?;
    ranges.is_empty().then_some(range)
}

/// Whether FR-093 lowers a [`NodeKind::Coerce`] of an `operand`-typed node
/// into `interval` to a `filament.op.numeric.narrow` node: an integer whose
/// type the target range contains is admitted with no node.
pub(crate) fn coerce_builds_narrow(operand: &ValueType, interval: &IntegerInterval) -> bool {
    !matches!(operand, ValueType::Int(source)
        if interval.contains(source.lower()) && interval.contains(source.upper()))
}

/// Whether a checked [`NodeKind::Coerce`] around `operand` lowers to a
/// `filament.op.numeric.narrow` application. Integer division and reads of
/// its binders lower at Integer, so their bounded coercions remain explicit
/// even when the checked interval already fits inside the target.
pub(crate) fn coerce_node_builds_narrow(
    operand: CheckedNode<'_>,
    interval: &IntegerInterval,
) -> bool {
    coerce_builds_narrow(&operand.lowered_value_type(), interval)
}

/// Compute integer lowering types once per arena. Local reads may precede
/// the stored root of their bound value, so follow those dependencies with
/// an explicit stack rather than relying on arena order or host recursion.
fn lowered_integer_types(nodes: &[Node]) -> Vec<bool> {
    let bindings: std::collections::HashMap<_, _> = nodes
        .iter()
        .filter_map(|node| match node.kind {
            NodeKind::Let { slot, value, .. } => Some((slot, value)),
            _ => None,
        })
        .collect();
    let dependencies = |node: &Node| -> Vec<NodeId> {
        if !matches!(node.value_type, ValueType::Int(_) | ValueType::Integer) {
            return Vec::new();
        }
        match &node.kind {
            NodeKind::Local(slot) => bindings.get(slot).copied().into_iter().collect(),
            NodeKind::If {
                then, otherwise, ..
            } => vec![*then, *otherwise],
            NodeKind::Let { body, .. } => vec![*body],
            NodeKind::Case { arms, .. } => arms.iter().map(|arm| arm.body).collect(),
            _ => Vec::new(),
        }
    };
    let mut found = vec![None; nodes.len()];
    for index in 0..nodes.len() {
        let mut pending = vec![(NodeId(index), false)];
        while let Some((id, exit)) = pending.pop() {
            if found[id.0].is_some() {
                continue;
            }
            let node = &nodes[id.0];
            let children = dependencies(node);
            if exit {
                found[id.0] = Some(
                    matches!(node.value_type, ValueType::Integer)
                        || matches!(node.kind, NodeKind::IntegerDivision { .. })
                        || children.iter().any(|id| found[id.0] == Some(true)),
                );
            } else {
                pending.push((id, true));
                pending.extend(children.into_iter().map(|id| (id, false)));
            }
        }
    }
    found
        .into_iter()
        .map(|value| value.unwrap_or(false))
        .collect()
}

/// The type a [`NodeKind::ConvertScalar`] of an `operand`-typed node
/// converts to, when FR-093 lowers it to a node: a conversion to the
/// operand's own type builds none.
pub(crate) fn scalar_conversion_target<'t>(
    target: &'t EqualityOperand,
    operand: &'t ValueType,
) -> Option<&'t ValueType> {
    let target = target.target().unwrap_or(operand);
    (target != operand).then_some(target)
}

pub(crate) fn node_children(kind: &NodeKind<NodeId>) -> Vec<NodeId> {
    let mut children = Vec::new();
    let result = try_for_each_node_child(kind, &mut |child| {
        children.push(child);
        Ok::<(), std::convert::Infallible>(())
    });
    match result {
        Ok(()) => children,
        Err(never) => match never {},
    }
}

#[implements("FR-226-AC-13")]
pub(crate) fn try_for_each_node_child<C: Copy, L, E>(
    kind: &NodeKind<C, L>,
    child: &mut impl FnMut(C) -> Result<(), E>,
) -> Result<(), E> {
    match kind {
        NodeKind::Literal(_)
        | NodeKind::ReferenceLiteral { .. }
        | NodeKind::Local(_)
        | NodeKind::ProtocolReference { .. }
        | NodeKind::StepRead { .. }
        | NodeKind::PopulationObjects { .. }
        | NodeKind::NamedPopulation { .. } => Ok(()),
        NodeKind::Seq {
            low, high, body, ..
        } => [*low, *high, *body].into_iter().try_for_each(child),
        NodeKind::Coerce(operand, _)
        | NodeKind::Negate(operand)
        | NodeKind::QuantityNegate(operand)
        | NodeKind::Not(operand)
        | NodeKind::Field { operand, .. }
        | NodeKind::Attribute {
            reference: operand, ..
        }
        | NodeKind::History {
            reference: operand, ..
        }
        | NodeKind::Navigate {
            reference: operand, ..
        }
        | NodeKind::Present(operand)
        | NodeKind::PlacePresence {
            reference: operand, ..
        }
        | NodeKind::SlotPresence {
            reference: operand, ..
        }
        | NodeKind::Value(operand)
        | NodeKind::OptionSome(operand)
        | NodeKind::ConvertCollection { operand, .. }
        | NodeKind::ConvertScalar(_, operand)
        | NodeKind::ConvertText(_, operand)
        | NodeKind::IeeeToRational(operand, _)
        | NodeKind::RationalNegate(operand, _)
        | NodeKind::DecimalNegate(operand, _)
        | NodeKind::ConvertDecimal(operand, _)
        | NodeKind::Flatten(operand)
        | NodeKind::Size(operand)
        | NodeKind::BytesLength(operand)
        | NodeKind::DropFirst(operand)
        | NodeKind::Pre(operand) => [*operand].into_iter().try_for_each(child),
        NodeKind::PlaceReference {
            reference, slots, ..
        } => {
            child(*reference)?;
            slots.iter().copied().try_for_each(child)
        }
        NodeKind::Let { value, body, .. } => [*value, *body].into_iter().try_for_each(child),
        NodeKind::If {
            condition,
            then,
            otherwise,
        } => [*condition, *then, *otherwise]
            .into_iter()
            .try_for_each(child),
        NodeKind::Arithmetic(_, left, right)
        | NodeKind::IntegerDivision { left, right, .. }
        | NodeKind::Divide { left, right, .. }
        | NodeKind::Rational { left, right, .. }
        | NodeKind::Decimal { left, right, .. }
        | NodeKind::Ieee(_, _, left, right)
        | NodeKind::Quantity(_, left, right)
        | NodeKind::QuantityScale {
            quantity: left,
            factor: right,
        }
        | NodeKind::QuantityScaleDiv {
            quantity: left,
            factor: right,
        }
        | NodeKind::Index {
            collection: left,
            index: right,
            ..
        }
        | NodeKind::QuantityPower(left, right)
        | NodeKind::Order(_, _, left, right)
        | NodeKind::Equality(_, _, left, right)
        | NodeKind::IeeeNumericEquality(left, right)
        | NodeKind::IeeeTotalOrder(_, left, right)
        | NodeKind::IeeeBitIdentical(left, right)
        | NodeKind::BytesConcat(left, right)
        | NodeKind::Connective(_, _, left, right)
        | NodeKind::Contains(left, right)
        | NodeKind::RemoveOne(left, right)
        | NodeKind::Reaches {
            source: left,
            target: right,
            ..
        }
        | NodeKind::ReachesEnd {
            source: left,
            target: right,
            ..
        } => [*left, *right].into_iter().try_for_each(child),
        NodeKind::TupleProject { operand, .. } | NodeKind::StepIdentityProject { operand, .. } => {
            [*operand].into_iter().try_for_each(child)
        }
        NodeKind::IeeeSquareRoot(_, operand) => [*operand].into_iter().try_for_each(child),
        NodeKind::IeeeFloat32Fma(_, first, second, third)
        | NodeKind::IeeeFloat64Fma(_, first, second, third) => {
            [*first, *second, *third].into_iter().try_for_each(child)
        }
        NodeKind::Call { arguments, .. }
        | NodeKind::ImportedCall { arguments, .. }
        | NodeKind::Tuple { arguments, .. }
        | NodeKind::UnionValue { arguments, .. } => arguments.iter().copied().try_for_each(child),
        NodeKind::Record { slots, .. } => slots
            .iter()
            .filter_map(|slot| match slot {
                RecordSlot::<C>::Present(node) => Some(*node),
                RecordSlot::<C>::Absent | RecordSlot::<C>::Null => None,
            })
            .try_for_each(child),
        NodeKind::Collection { elements, .. } => elements.iter().copied().try_for_each(child),
        NodeKind::Map { entries, .. } => entries
            .iter()
            .flat_map(|(key, value)| [*key, *value])
            .try_for_each(child),
        NodeKind::Query { source, body, .. } => [*source, *body].into_iter().try_for_each(child),
        NodeKind::Fold {
            source,
            step,
            identity,
            ..
        } => {
            child(*source)?;
            if let Some(identity) = identity {
                child(*identity)?;
            }
            child(*step)
        }
        NodeKind::AllInstances { population } => [*population].into_iter().try_for_each(child),
        NodeKind::Case {
            scrutinee, arms, ..
        } => std::iter::once(*scrutinee)
            .chain(arms.iter().map(|arm| arm.body))
            .try_for_each(child),
        NodeKind::Lookup {
            population,
            reference,
            ..
        } => [*population, *reference].into_iter().try_for_each(child),
        NodeKind::Dispatch {
            receiver,
            arguments,
            ..
        } => {
            child(*receiver)?;
            arguments.iter().copied().try_for_each(child)
        }
        // Not the S3 seam (`Machine::apply`'s own doc, `fsl-eval`): this
        // is `NodeKind`'s own module, so its match gets an unconditional
        // probe arm rather than being left to break.
        #[cfg(seam_probe)]
        NodeKind::__SeamProbe => unreachable!("never constructed outside the probe build"),
    }
}

#[cfg(all(test, feature = "test-heavy"))]
mod tests {
    use super::*;
    use filament_checked::node::NodeKind as EvaluatorNodeKind;
    use filament_exact::MapType;
    use filament_semantic_value::location::ExpressionOwner as Origin;
    use ix_trace_rs::trace;

    /// How many nodes the deep body holds.
    const DEEP: usize = 100_000;

    #[trace("FR-400-AC-2")]
    #[test]
    fn evaluator_view_preserves_root_and_child_indices() {
        let source = CheckedBody::fixture(
            vec![ValueType::Integer],
            |ids| NodeKind::Negate(ids[0]),
            ValueType::Integer,
        );
        let source_root = source.root();
        let source_child = source_root.children()[0];
        let evaluator = source.evaluator_view();
        let evaluator_root = source_root.evaluator_node();
        let evaluator_child = source_child.evaluator_node();

        assert!(matches!(
            evaluator_root.kind(),
            EvaluatorNodeKind::Negate(_)
        ));
        assert_eq!(evaluator.len(), source.len());
        assert_eq!(evaluator_root.children().len(), 1);
        assert_eq!(evaluator_root.id().index(), source_root.id().index());
        assert_eq!(
            evaluator_root.children()[0].id().index(),
            source_child.id().index()
        );
        assert_eq!(evaluator_child.id().index(), source_child.id().index());
        assert_eq!(evaluator_child.value_type(), source_child.value_type());
        assert_eq!(evaluator_child.location(), source_child.location());
    }

    /// `-(-(… -x))`: [`DEEP`] nodes, the local read `slot` at the bottom.
    fn negations(slot: Slot) -> CheckedBody {
        let node = |kind| Node {
            kind,
            value_type: ValueType::Integer,
            location: Location::root(Origin::Expression),
            equality_producer: None,
            field_population: None,
            equality_range_context: None,
            type_argument: None,
            binder_annotation: None,
        };
        let mut builder = BodyBuilder::default();
        let mut operand = builder.push(node(NodeKind::Local(slot)));
        for _ in 2..DEEP {
            operand = builder.push(node(NodeKind::Negate(operand)));
        }
        builder.finish(node(NodeKind::Negate(operand)))
    }

    /// A literal holding a float, alone or inside an option, or a
    /// population has no canonical key, and still equals its own clone and
    /// differs from another bit pattern or identity.
    #[trace("TC-725", "FR-258-AC-1")]
    #[test]
    fn a_float_literal_equals_its_clone_and_differs_by_bit_pattern() {
        let float = |bits| Value::Float(filament_exact::IeeeValue::binary64(bits));
        let option = |bits| {
            filament_exact::OptionValue::present(
                filament_exact::ValueType::Float(filament_exact::FloatType::new(
                    filament_exact::IeeeWidth::Binary64,
                    filament_exact::RoundingMode::Exact,
                )),
                float(bits),
            )
            .expect("the payload fits its type")
        };
        let nan = CheckedLiteral(float(0x7ff8_0000_0000_0001));
        assert!(filament_exact::compare_keys(&nan.0, &nan.0).is_none());
        assert_eq!(nan, nan.clone());
        assert_ne!(nan, CheckedLiteral(float(0x7ff8_0000_0000_0002)));
        assert_ne!(nan, CheckedLiteral(float(0x3ff0_0000_0000_0000)));
        let nested = CheckedLiteral(option(0x7ff8_0000_0000_0001));
        assert_eq!(nested, nested.clone());
        assert_ne!(nested, CheckedLiteral(option(0x7ff8_0000_0000_0002)));
        // A population has no canonical key and is compared by identity.
        let population = |byte: u8| {
            Value::Population(filament_exact::PopulationId::new(
                filament_exact::NodeKey::new(
                    "fixture".to_owned(),
                    vec![filament_exact::PathSegment::Text(format!("p{byte}"))],
                    0,
                )
                .expect("a fixture key"),
            ))
        };
        let one = CheckedLiteral(population(1));
        assert!(filament_exact::compare_keys(&one.0, &one.0).is_none());
        assert_eq!(one, one.clone());
        assert_ne!(one, CheckedLiteral(population(2)));
    }

    /// A clock-place reference traverses its owner before each slot selector.
    #[trace("TC-685", "NFR-141-AC-6")]
    #[test]
    fn place_reference_children_visit_owner_then_selectors_in_order() {
        let place = NodeKey::new(
            "fixture".to_owned(),
            vec![filament_exact::PathSegment::Text("clock".to_owned())],
            0,
        )
        .expect("a valid place key");
        let kind = NodeKind::PlaceReference {
            reference: NodeId(8),
            place,
            slots: vec![NodeId(3), NodeId(2)],
        };

        assert_eq!(
            NodeChildIds::new(&kind).collect::<Vec<_>>(),
            [NodeId(8), NodeId(3), NodeId(2)]
        );
        let mut visited = Vec::new();
        let result = try_for_each_node_child(&kind, &mut |child| {
            visited.push(child);
            if child == NodeId(3) {
                Err(filament_exact::CancelCause::Deadline)
            } else {
                Ok(())
            }
        });
        assert_eq!(result, Err(filament_exact::CancelCause::Deadline));
        assert_eq!(visited, [NodeId(8), NodeId(3)]);
    }

    /// Child access exposes direct operands as an exact-size iterator.
    #[trace("NFR-141-AC-6")]
    #[test]
    fn checked_children_iterate_direct_operands_in_order() {
        let node = |kind| Node {
            kind,
            value_type: ValueType::Integer,
            location: Location::root(Origin::Expression),
            equality_producer: None,
            field_population: None,
            equality_range_context: None,
            type_argument: None,
            binder_annotation: None,
        };
        let mut builder = BodyBuilder::default();
        let child = builder.push(node(NodeKind::Local(0)));
        let body = builder.finish(node(NodeKind::Negate(child)));

        let mut children = body.root().children_iter();
        assert_eq!(children.len(), 1);
        assert_eq!(children.next().expect("one direct operand").id(), child);
        assert!(children.next().is_none());
    }

    /// Child traversal preserves evaluation order when callers walk from
    /// either end, without materializing an intermediate child list.
    #[trace("NFR-141-AC-6")]
    #[test]
    fn child_ids_support_mixed_front_and_back_iteration() {
        let kind: NodeKind<NodeId> = NodeKind::If {
            condition: NodeId(8),
            then: NodeId(3),
            otherwise: NodeId(2),
        };
        let mut children = NodeChildIds::new(&kind);

        assert_eq!(children.len(), 3);
        assert_eq!(children.next(), Some(NodeId(8)));
        assert_eq!(children.next_back(), Some(NodeId(2)));
        assert_eq!(children.len(), 1);
        assert_eq!(children.next(), Some(NodeId(3)));
        assert_eq!(children.next_back(), None);
    }

    #[trace("NFR-141-AC-6")]
    #[test]
    fn map_child_ids_preserve_key_value_order_from_both_ends() {
        let kind: NodeKind<NodeId> = NodeKind::Map {
            map_type: MapType::new(ValueType::Integer, ValueType::Integer, None)
                .expect("integer map key type"),
            entries: vec![(NodeId(1), NodeId(2)), (NodeId(3), NodeId(4))],
        };
        let mut children = NodeChildIds::new(&kind);

        assert_eq!(children.len(), 4);
        assert_eq!(children.next(), Some(NodeId(1)));
        assert_eq!(children.next_back(), Some(NodeId(4)));
        assert_eq!(children.next_back(), Some(NodeId(3)));
        assert_eq!(children.next(), Some(NodeId(2)));
        assert!(children.next().is_none());
    }

    /// FR-258 behaviour 2: a 100,000-deep checked body clones, compares
    /// equal to its clone and unequal to a body differing at its deepest
    /// node, walks every node, formats for debug and drops on a 512 KiB
    /// stack, since each of those runs over the arena's one vector.
    #[trace("TC-725", "FR-258-AC-1")]
    #[test]
    fn a_100000_deep_checked_body_clones_compares_formats_and_drops_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let body = negations(0);
                assert_eq!(body.len(), DEEP);
                assert_eq!(body.root().descendants().len(), DEEP);
                let clone = body.clone();
                assert_eq!(clone, body);
                assert_ne!(negations(1), body);
                assert!(format!("{clone:?}").matches("Negate").count() == DEEP - 1);
                drop(clone);
                drop(body);
            })
            .expect("the thread spawns")
            .join()
            .expect("the deep body completes on a 512 KiB stack");
    }
}
