// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private cursors over the actual admitted source and package node storage.
//!
//! These handles borrow B1 nodes. They neither rebuild a checked expression nor
//! call the producer evaluator; the checker driver owns their execution.

use filament_checked::model::dispatch::DispatchOperation;
use filament_checked::node::{CheckedLiteral, NodeKind, RecordField};
use filament_exact::{EffectiveId, NodeKey, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::enumeration::EnumMemberIndex;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::{BareWorld, ReaderProtocolProjection};
use filament_checked::CheckedNode;
use filament_checked::node::NodeChildIds;
use filament_checked::node::NodeId;
use fsl_semantics::CheckedGraph;
use ix_trace_rs::implements;

/// The read operations required by the single checker-owned interpreter.
pub(super) trait Cursor<'a>: Copy + 'a {
    type Child: Copy + 'a;
    fn kind(self) -> &'a NodeKind<Self::Child, CheckedLiteral>;
    fn at(self, child: Self::Child) -> Self;
    fn value_type(self) -> &'a ValueType;
    fn location(self) -> Option<&'a ExpressionLocation>;
    fn occurrence(self) -> Option<&'a OccurrenceKey> {
        None
    }
    fn runtime_position(self) -> Option<usize> {
        None
    }
    fn callee(self, graph: Option<&'a CheckedGraph>, function: usize) -> Option<(Self, usize)>;
    fn callee_name(self, graph: Option<&'a CheckedGraph>, function: usize) -> Option<&'a str>;
    fn children_iter(self) -> Children<'a, Self> {
        Children {
            parent: self,
            ids: NodeChildIds::new(self.kind()),
        }
    }
}

pub(super) struct Children<'a, C: Cursor<'a>> {
    parent: C,
    ids: NodeChildIds<'a, C::Child>,
}
impl<'a, C: Cursor<'a>> Iterator for Children<'a, C> {
    type Item = C;
    fn next(&mut self) -> Option<C> {
        self.ids.next().map(|id| self.parent.at(id))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.ids.size_hint()
    }
}
impl<'a, C: Cursor<'a>> DoubleEndedIterator for Children<'a, C> {
    fn next_back(&mut self) -> Option<C> {
        self.ids.next_back().map(|id| self.parent.at(id))
    }
}
impl<'a, C: Cursor<'a>> ExactSizeIterator for Children<'a, C> {}

impl<'a> Cursor<'a> for CheckedNode<'a> {
    type Child = NodeId;
    fn kind(self) -> &'a NodeKind<NodeId, CheckedLiteral> {
        self.kind()
    }
    fn at(self, child: NodeId) -> Self {
        self.at(child)
    }
    fn value_type(self) -> &'a ValueType {
        self.value_type()
    }
    fn location(self) -> Option<&'a ExpressionLocation> {
        Some(self.location())
    }
    fn callee(self, graph: Option<&'a CheckedGraph>, function: usize) -> Option<(Self, usize)> {
        let function = graph?.function_state(function)?;
        Some((function.body, function.slots))
    }
    fn callee_name(self, graph: Option<&'a CheckedGraph>, function: usize) -> Option<&'a str> {
        Some(graph?.function_state(function)?.name)
    }
}

impl<'a> Cursor<'a> for filament_checked::CheckedNode<'a> {
    type Child = filament_checked::node::NodeId;
    fn kind(self) -> &'a NodeKind<Self::Child, CheckedLiteral> {
        self.kind()
    }
    fn at(self, child: Self::Child) -> Self {
        self.at(child)
    }
    fn value_type(self) -> &'a ValueType {
        self.value_type()
    }
    fn location(self) -> Option<&'a ExpressionLocation> {
        Some(self.location())
    }
    fn callee(self, graph: Option<&'a CheckedGraph>, function: usize) -> Option<(Self, usize)> {
        let function = graph?.function_state(function)?;
        Some((function.body.evaluator_node(), function.slots))
    }
    fn callee_name(self, graph: Option<&'a CheckedGraph>, function: usize) -> Option<&'a str> {
        Some(graph?.function_state(function)?.name)
    }
}

/// An address in one actual admitted B1 projection, including its own callees.
#[derive(Clone, Copy)]
pub(super) struct BareCursor<'a> {
    projection: &'a ReaderProtocolProjection,
    index: usize,
}
impl<'a> BareCursor<'a> {
    pub(super) fn root(projection: &'a ReaderProtocolProjection) -> Self {
        Self {
            projection,
            index: projection.root(),
        }
    }
}
impl<'a> Cursor<'a> for BareCursor<'a> {
    type Child = usize;
    fn kind(self) -> &'a NodeKind<usize, CheckedLiteral> {
        self.projection
            .kind(self.index)
            .expect("admitted projection node exists")
    }
    fn at(self, child: usize) -> Self {
        Self {
            projection: self.projection,
            index: child,
        }
    }
    fn value_type(self) -> &'a ValueType {
        self.projection
            .value_type(self.index)
            .expect("admitted projection type exists")
    }
    fn location(self) -> Option<&'a ExpressionLocation> {
        self.projection.location(self.index)
    }
    fn occurrence(self) -> Option<&'a OccurrenceKey> {
        self.projection.occurrence(self.index)
    }
    fn runtime_position(self) -> Option<usize> {
        self.projection.runtime_position(self.index)
    }
    fn callee(self, _graph: Option<&'a CheckedGraph>, function: usize) -> Option<(Self, usize)> {
        let function = self.projection.function(function)?;
        Some((self.at(function.body), function.slots))
    }
    fn callee_name(self, _graph: Option<&'a CheckedGraph>, function: usize) -> Option<&'a str> {
        Some(self.projection.function(function)?.name)
    }
}

/// Borrowed declaration storage selected by the authenticated route.
#[derive(Clone, Copy)]
pub(super) enum World<'a> {
    Source(&'a CheckedGraph),
    Bare(&'a BareWorld),
}
impl<'a> World<'a> {
    #[implements("FR-359-AC-1", "FR-359-AC-2")]
    pub(super) fn record_slot(self, declaration: &NodeKey, field: &RecordField) -> Option<usize> {
        match self {
            Self::Source(graph) => graph.evaluator_scope().record_slot(declaration, field),
            Self::Bare(world) => {
                let CompositeShape::Record(fields) =
                    world.types().composite(declaration.clone())?.shape()
                else {
                    return None;
                };
                fields
                    .iter()
                    .position(|candidate| candidate.name() == field.name())
            }
        }
    }

    pub(super) fn types(self) -> &'a TypeEnvironment {
        match self {
            Self::Source(graph) => graph.evaluator_scope().types(),
            Self::Bare(world) => world.types(),
        }
    }
    pub(super) fn has_ieee_profile(self) -> bool {
        match self {
            Self::Source(graph) => graph.evaluator_scope().has_ieee_profile(),
            Self::Bare(world) => world.has_ieee_profile(),
        }
    }
    pub(super) fn enum_member_index(self) -> &'a EnumMemberIndex {
        match self {
            Self::Source(graph) => graph.evaluator_scope().enum_member_index(),
            Self::Bare(world) => world.enum_members(),
        }
    }
    pub(super) fn graph(self) -> Option<&'a CheckedGraph> {
        match self {
            Self::Source(graph) => Some(graph),
            Self::Bare(_) => None,
        }
    }
    pub(super) fn dispatch_operations(self) -> &'a [DispatchOperation] {
        match self {
            Self::Source(graph) => graph.evaluator_scope().dispatch_operations(),
            Self::Bare(_) => &[],
        }
    }
    pub(super) fn object_type_node(self, id: EffectiveId) -> Option<String> {
        self.graph()?
            .object_type_key(id)
            .map(|key| key.node.clone())
    }
    pub(super) fn imported(self, callee: &NodeKey) -> Option<&'a CheckedGraph> {
        self.graph()?.scope().imported_graph(callee)
    }
}
