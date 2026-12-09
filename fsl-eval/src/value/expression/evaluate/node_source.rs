// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked nodes the S6a [`super::Machine`] walks (FR-390 "One admitted
//! checked-term view"): one machine over any source of checked nodes.

use filament_checked::node::{CheckedLiteral, CheckedNode as EvaluatorCheckedNode, NodeKind};
use filament_exact::{Value, ValueType};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_checked::node::CheckedChildren;
use filament_checked::CheckedNode;
use filament_checked::node::NodeChildIds;
use filament_checked::node::NodeId;
use fsl_semantics::CheckedGraph;
use ix_trace_rs::implements;

/// A handle to one checked node, from which its operands and the bodies of
/// the functions it calls are reached.
///
/// The machine matches `kind` by reference on every visit, so a source must
/// own its stored operations for `'a`: the checked arena stores
/// `NodeKind<NodeId, CheckedLiteral>`, and a reader source stores its
/// projected `NodeKind<Child, &'a Value>` operations (the `operation` of a
/// `filament_checked::NodeRead`) once, rather than rebuilding one per visit.
/// Returning the operation by value instead would clone every operand vector
/// and owned metadata on each visit of the hot evaluation loop.
pub(crate) trait NodeSource<'a>: Copy + 'a {
    /// What a [`NodeKind`] of this source names an operand by.
    type Child: Copy + 'a;

    /// How a [`NodeKind::Literal`] of this source holds its value: an owned
    /// [`CheckedLiteral`] in the checked arena, a borrowed `&'a Value` in a
    /// `NodeRead` operation. The machine reads it only through
    /// [`NodeSource::literal`].
    type Literal: 'a;

    /// Allocation-free direct operands in evaluation order.
    type Children: DoubleEndedIterator<Item = Self> + ExactSizeIterator;

    /// What the node computes, borrowed from the source for `'a`.
    fn kind(self) -> &'a NodeKind<Self::Child, Self::Literal>;

    /// The value a [`NodeKind::Literal`] of this source holds.
    fn literal(literal: &'a Self::Literal) -> &'a Value;

    /// The operand `child` names, in this node's source.
    fn at(self, child: Self::Child) -> Self;

    /// The node's checked static type.
    fn value_type(self) -> &'a ValueType;

    /// The node's location: a checked node's source location; a reader
    /// node's admitted location, `None` where the admitted wire carries none
    /// for it (FR-390, FSpec FR-322-AC-310). A source never supplies a
    /// location it does not hold.
    fn location(self) -> Option<&'a Location>;

    /// A runtime-only position for a projected root operand. Source locations
    /// remain independently absent where the admitted wire carries none.
    #[implements("FR-531-AC-71")]
    fn runtime_position(self) -> Option<usize> {
        None
    }

    /// The occurrence key of the node's application where the source holds
    /// it beside the node: a reader node's paired `protocol_locations`
    /// row; `None` for a checked node, whose occurrence the checked graph
    /// names by location.
    fn occurrence(self) -> Option<OccurrenceKey>;

    /// The admitted occurrence without materializing its owned role string.
    fn occurrence_ref(self) -> Option<&'a OccurrenceKey>;

    /// The original reader projection and node index, when this is a reader
    /// node. Equal authored locations do not substitute for this identity.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn reader_point(self) -> Option<(&'a fsl_package::ReaderProtocolProjection, usize)> {
        None
    }

    /// Direct operands in evaluation order.
    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children;

    /// Visit direct operands without allocating a list, stopping on denial.
    fn try_for_each_child<E>(self, child: &mut impl FnMut(Self) -> Result<(), E>) -> Result<(), E>;

    /// Function `function` of `graph`, the package a call at this node
    /// evaluates against: a `NodeKind::Call` index, an imported library's
    /// function, or a dispatch candidate's body or precondition.
    ///
    /// `graph` is the function table of the checked source only: the
    /// machine's current package, or the imported library an
    /// `ImportedCall` resolves to; a bytes-only package has none. A source
    /// whose functions live elsewhere resolves `function` against its own
    /// table and ignores `graph`.
    fn callee(self, graph: Option<&'a CheckedGraph>, function: usize) -> Option<Callee<'a, Self>>;
}

/// Maps an allocation-free child-id iterator back to its source's node handles.
pub(crate) struct NodeChildren<'a, N: NodeSource<'a>> {
    parent: N,
    ids: NodeChildIds<'a, N::Child>,
}

impl<'a, N: NodeSource<'a>> NodeChildren<'a, N> {
    #[implements("NFR-141-AC-6")]
    pub(crate) fn new(parent: N) -> Self {
        Self {
            parent,
            ids: NodeChildIds::new(parent.kind()),
        }
    }
}

impl<'a, N: NodeSource<'a>> Iterator for NodeChildren<'a, N> {
    type Item = N;

    #[implements("NFR-141-AC-6")]
    fn next(&mut self) -> Option<Self::Item> {
        self.ids.next().map(|child| self.parent.at(child))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.ids.size_hint()
    }
}

impl<'a, N: NodeSource<'a>> DoubleEndedIterator for NodeChildren<'a, N> {
    #[implements("NFR-141-AC-6")]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.ids.next_back().map(|child| self.parent.at(child))
    }
}

impl<'a, N: NodeSource<'a>> ExactSizeIterator for NodeChildren<'a, N> {}

impl<'a, N: NodeSource<'a>> std::iter::FusedIterator for NodeChildren<'a, N> {}

/// A called function's body, as a node of the caller's source.
pub(crate) struct Callee<'a, N> {
    /// The declared name.
    pub(crate) name: &'a str,
    /// The body's root.
    pub(crate) body: N,
    /// The evaluation slot count.
    pub(crate) slots: usize,
}

impl<'a> NodeSource<'a> for CheckedNode<'a> {
    type Child = NodeId;
    type Literal = CheckedLiteral;
    type Children = CheckedChildren<'a>;

    fn kind(self) -> &'a NodeKind<NodeId> {
        CheckedNode::kind(self)
    }

    fn literal(literal: &'a CheckedLiteral) -> &'a Value {
        &literal.0
    }

    fn at(self, child: NodeId) -> Self {
        CheckedNode::at(self, child)
    }

    fn value_type(self) -> &'a ValueType {
        CheckedNode::value_type(self)
    }

    fn location(self) -> Option<&'a Location> {
        Some(CheckedNode::location(self))
    }

    fn occurrence(self) -> Option<OccurrenceKey> {
        None
    }

    #[implements("FR-107-AC-23")]
    fn occurrence_ref(self) -> Option<&'a OccurrenceKey> {
        None
    }

    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children {
        CheckedNode::children_iter(self)
    }

    #[implements("FR-107-AC-23")]
    fn try_for_each_child<E>(self, child: &mut impl FnMut(Self) -> Result<(), E>) -> Result<(), E> {
        CheckedNode::try_for_each_child(self, child)
    }

    fn callee(self, graph: Option<&'a CheckedGraph>, function: usize) -> Option<Callee<'a, Self>> {
        graph?.function_state(function).map(|state| Callee {
            name: state.name,
            body: state.body,
            slots: state.slots,
        })
    }
}

impl<'a> NodeSource<'a> for EvaluatorCheckedNode<'a> {
    type Child = filament_checked::node::NodeId;
    type Literal = CheckedLiteral;
    type Children = NodeChildren<'a, Self>;

    fn kind(self) -> &'a NodeKind<Self::Child, Self::Literal> {
        EvaluatorCheckedNode::kind(self)
    }

    fn literal(literal: &'a CheckedLiteral) -> &'a Value {
        &literal.0
    }

    fn at(self, child: Self::Child) -> Self {
        EvaluatorCheckedNode::at(self, child)
    }

    fn value_type(self) -> &'a ValueType {
        EvaluatorCheckedNode::value_type(self)
    }

    fn location(self) -> Option<&'a Location> {
        Some(EvaluatorCheckedNode::location(self))
    }

    fn occurrence(self) -> Option<OccurrenceKey> {
        None
    }

    #[implements("FR-107-AC-23")]
    fn occurrence_ref(self) -> Option<&'a OccurrenceKey> {
        None
    }

    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children {
        NodeChildren::new(self)
    }

    #[implements("NFR-141-AC-6")]
    fn try_for_each_child<E>(self, child: &mut impl FnMut(Self) -> Result<(), E>) -> Result<(), E> {
        for node in NodeChildren::new(self) {
            child(node)?;
        }
        Ok(())
    }

    fn callee(self, graph: Option<&'a CheckedGraph>, function: usize) -> Option<Callee<'a, Self>> {
        graph?
            .evaluator_functions()
            .function_state(function)
            .map(|state| Callee {
                name: state.name(),
                body: state.body(),
                slots: state.slots(),
            })
    }
}
