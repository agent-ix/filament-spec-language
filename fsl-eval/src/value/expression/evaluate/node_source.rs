// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked nodes the S6a [`super::Machine`] walks (FR-390 "One admitted
//! checked-term view"): one machine over any source of checked nodes.

use filament_checked::node::{CheckedLiteral, CheckedNode, NodeId, NodeKind};
use filament_exact::{Value, ValueType};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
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

    /// Direct operands in evaluation order.
    fn children(self) -> Vec<Self>;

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

    fn children(self) -> Vec<Self> {
        CheckedNode::children(self)
    }

    #[implements("FR-107-AC-23")]
    fn try_for_each_child<E>(self, child: &mut impl FnMut(Self) -> Result<(), E>) -> Result<(), E> {
        CheckedNode::try_for_each_child(self, child)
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
