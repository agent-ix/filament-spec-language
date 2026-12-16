// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow the original checked or package node at the plan reader boundary.

use filament_checked::node::{CheckedLiteral, CheckedNode, NodeId, NodeKind};
use filament_exact::{Value, ValueType};
use filament_semantic_value::location::ExpressionLocation;

use super::node_source::NodeSource;
pub use super::plan_classification::{
    elapsed_objective_increases, is_field, is_step_sum, plan_time_boundaries, reads_field,
    step_sum_node,
};
pub use super::reader_source::{ReaderChildren, ReaderNode};

/// The original evaluator term operations needed by plan readers.
/// Both implementations borrow admitted nodes; they construct no terms.
pub trait PlanNode<'a>: Copy + 'a {
    /// An operand identifier belonging to this node's original arena.
    type Child: Copy + 'a;
    /// The admitted operation and its original operand identifiers.
    fn kind(self) -> &'a NodeKind<Self::Child, CheckedLiteral>;
    /// Follow one of this operation's admitted operands.
    fn at(self, child: Self::Child) -> Self;
    /// The original checked static type.
    fn value_type(self) -> &'a ValueType;
    /// Direct operands in their original evaluation order.
    fn children(self) -> impl DoubleEndedIterator<Item = Self> + ExactSizeIterator;
    /// The original expression location, when the owner supplies one.
    fn location(self) -> Option<&'a ExpressionLocation>;
    /// Whether both handles select the same original arena node.
    fn same_node(self, other: Self) -> bool;
    /// The value of an admitted literal.
    fn literal(literal: &'a CheckedLiteral) -> &'a Value {
        &literal.0
    }
}

impl<'a> PlanNode<'a> for CheckedNode<'a> {
    type Child = NodeId;
    fn same_node(self, other: Self) -> bool {
        self.id() == other.id() && std::ptr::eq(self.body(), other.body())
    }
    fn kind(self) -> &'a NodeKind<NodeId, CheckedLiteral> {
        CheckedNode::kind(self)
    }
    fn at(self, child: NodeId) -> Self {
        CheckedNode::at(self, child)
    }
    fn value_type(self) -> &'a ValueType {
        CheckedNode::value_type(self)
    }
    fn children(self) -> impl DoubleEndedIterator<Item = Self> + ExactSizeIterator {
        NodeSource::children(self)
    }
    fn location(self) -> Option<&'a ExpressionLocation> {
        Some(CheckedNode::location(self))
    }
}

impl<'a> PlanNode<'a> for ReaderNode<'a> {
    type Child = usize;
    fn same_node(self, other: Self) -> bool {
        ReaderNode::same_node(self, other)
    }
    fn kind(self) -> &'a NodeKind<usize, CheckedLiteral> {
        NodeSource::kind(self)
    }
    fn at(self, child: usize) -> Self {
        NodeSource::at(self, child)
    }
    fn value_type(self) -> &'a ValueType {
        NodeSource::value_type(self)
    }
    fn children(self) -> impl DoubleEndedIterator<Item = Self> + ExactSizeIterator {
        NodeSource::children(self)
    }
    fn location(self) -> Option<&'a ExpressionLocation> {
        NodeSource::location(self)
    }
}
