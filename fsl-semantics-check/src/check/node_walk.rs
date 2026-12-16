// SPDX-License-Identifier: AGPL-3.0-or-later
//! Walks over the provider's checked expression bodies that only the checker
//! needs (FR-400): every node under a node, and the facts read off those
//! nodes. The provider owns the body and the node accessors; these are the
//! FSL-only readers, as free functions.

use std::collections::BTreeSet;
use std::convert::Infallible;
use std::ops::ControlFlow;

use filament_checked::model::dispatch::DispatchTable;
use filament_checked::node::{CollectionLoss, CollectionProperty};
use filament_checked::{CheckedNode, NodeKind};
use filament_exact::ValueType;
use filament_semantic_value::location::ExpressionLocation as Location;
use ix_trace_rs::implements;

/// The checker-only walks over a checked node's subtree, as methods so the
/// call sites read as they did on the FSL node. The provider owns the node
/// type, so these live in a local trait.
pub trait NodeWalk<'a> {
    /// Every node of the tree under this one in pre-order.
    fn descendants(self) -> Vec<CheckedNode<'a>>;
    /// Every `convert` loss in pre-order.
    fn losses(self) -> Vec<CollectionLoss>;
    /// Every `deref(r).f` location.
    fn dereferences(self) -> Vec<Location>;
    /// Every function index a `NodeKind::Call` names, in pre-order.
    fn callees(self) -> Vec<usize>;
    /// Every protocol index a `NodeKind::StepRead` reads.
    fn step_read_protocols(self) -> Vec<usize>;
    /// Every protocol index a protocol reference or step read names.
    fn protocol_references(self) -> Vec<usize>;
}

impl<'a> NodeWalk<'a> for CheckedNode<'a> {
    fn descendants(self) -> Vec<CheckedNode<'a>> {
        descendants(self)
    }
    fn losses(self) -> Vec<CollectionLoss> {
        losses(self)
    }
    fn dereferences(self) -> Vec<Location> {
        dereferences(self)
    }
    fn callees(self) -> Vec<usize> {
        callees(self)
    }
    fn step_read_protocols(self) -> Vec<usize> {
        step_read_protocols(self)
    }
    fn protocol_references(self) -> Vec<usize> {
        protocol_references(self)
    }
}

/// Every node of the tree under `root` in pre-order, without host recursion.
#[implements("NFR-141-AC-6")]
pub(crate) fn descendants(root: CheckedNode<'_>) -> Vec<CheckedNode<'_>> {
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
    let ControlFlow::Continue(()) = filament_walk::walk(&mut collect, root);
    collect.visited
}

/// Every `convert` loss under `root` in pre-order.
pub(crate) fn losses(root: CheckedNode<'_>) -> Vec<CollectionLoss> {
    descendants(root)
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

/// Every `deref(r).f` location under `root`, whose target existence is a
/// runtime input requirement.
pub(crate) fn dereferences(root: CheckedNode<'_>) -> Vec<Location> {
    descendants(root)
        .into_iter()
        .filter(|node| matches!(node.kind(), NodeKind::Attribute { .. }))
        .map(|node| node.location().clone())
        .collect()
}

/// Every function index a `NodeKind::Call` under `root` names, in pre-order:
/// the callees whose keys this subtree's own key hashes (FR-093 `Call` row).
pub(crate) fn callees(root: CheckedNode<'_>) -> Vec<usize> {
    descendants(root)
        .into_iter()
        .filter_map(|node| match node.kind() {
            NodeKind::Call { function, .. } => Some(*function),
            _ => None,
        })
        .collect()
}

/// Every protocol declaration index a `NodeKind::StepRead` under `root`
/// reads (FSpec FR-828).
pub(crate) fn step_read_protocols(root: CheckedNode<'_>) -> Vec<usize> {
    descendants(root)
        .into_iter()
        .filter_map(|node| match node.kind() {
            NodeKind::StepRead { protocol, .. } => Some(*protocol),
            _ => None,
        })
        .collect()
}

/// Every protocol declaration index a `NodeKind::ProtocolReference` under
/// `root` names, in pre-order: the protocols whose clause keys this subtree's
/// own key hashes.
pub(crate) fn protocol_references(root: CheckedNode<'_>) -> Vec<usize> {
    descendants(root)
        .into_iter()
        .filter_map(|node| match node.kind() {
            NodeKind::ProtocolReference { protocol } | NodeKind::StepRead { protocol, .. } => {
                Some(*protocol)
            }
            _ => None,
        })
        .collect()
}

/// Every distinct function index `table` can reach: every entry's body and
/// every clause in its full static effective-precondition ancestry,
/// deduplicated, ascending. These are the FR-146 dispatch call-graph edges a
/// dispatched call through this table contributes, from every candidate, not
/// only the one a particular receiver's runtime type would select, and
/// regardless of runtime short-circuiting (TC-196 D08).
pub(crate) fn dispatch_callees(table: &DispatchTable) -> BTreeSet<usize> {
    let mut callees = BTreeSet::new();
    for (_, candidate) in table.entries() {
        callees.insert(candidate.body());
        callees.extend(candidate.precondition_clauses().iter().copied());
    }
    callees
}
