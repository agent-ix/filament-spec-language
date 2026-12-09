// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts about the nodes of provider-owned checked bodies (FR-400).
//!
//! A checked body is the provider's `filament_checked::CheckedBody`. The
//! facts the typer and the state-clause checker attach to its nodes, and the
//! per-node integer-lowering flag, are not part of that body. They live in
//! one [`SourceFacts`] accumulator per checking unit, keyed by the body's
//! [`BodyIdentity`] token and written when a body is published.
//!
//! Rules this module keeps:
//! * A key is a token, never a node location, so a body that is cloned or
//!   relocated keeps its facts.
//! * The map is ordered by an address that differs between runs: nothing
//!   iterates it, and no output follows its order.
//! * `lowered_integer` is computed once per body, when the body is published.

use std::collections::BTreeMap;

use filament_checked::construct;
use filament_checked::node::{AuthoredBound, BodyIdentity, BodyLookupKey, NodeId};
use filament_checked::{CheckedBody, Node, NodeKind};
use filament_exact::ValueType;
use filament_semantic_value::location::ExpressionLocation as Location;

use crate::check::ir::{EqualityProducerData, EqualityRangeContext};
use crate::value::member::TypeArgumentAlias;

/// The FSL facts of one node, each absent unless the checker set it.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct NodeFacts {
    /// Pre-wire equality facts retained from typing through lowering.
    pub(crate) equality_producer: Option<Box<EqualityProducerData>>,
    /// The authored bound of the population a field-edge `Reaches` walks.
    pub(crate) field_population: Option<Box<AuthoredBound>>,
    /// The peer that supplied a bounded integer type to an equality operand.
    pub(crate) equality_range_context: Option<EqualityRangeContext>,
    /// The alias the source wrote as an aggregate's type argument.
    pub(crate) type_argument: Option<TypeArgumentAlias>,
    /// The type an annotated `let` declares for its binder.
    pub(crate) binder_annotation: Option<ValueType>,
}

impl NodeFacts {
    fn is_empty(&self) -> bool {
        self.equality_producer.is_none()
            && self.field_population.is_none()
            && self.equality_range_context.is_none()
            && self.type_argument.is_none()
            && self.binder_annotation.is_none()
    }
}

/// What the accumulator holds for one published body. The entry keeps a
/// clone of the body's token so its key stays valid, and a hit is confirmed
/// with `ptr_eq`.
#[derive(Clone, Debug)]
struct BodyEntry {
    identity: BodyIdentity,
    facts: BTreeMap<usize, NodeFacts>,
    lowered_integer: Vec<bool>,
}

/// The per-unit accumulator of node facts, keyed by body identity.
#[derive(Clone, Debug, Default)]
pub(crate) struct SourceFacts {
    bodies: BTreeMap<BodyLookupKey, BodyEntry>,
}

impl SourceFacts {
    fn entry(&self, body: &CheckedBody) -> Option<&BodyEntry> {
        let entry = self.bodies.get(&body.identity().lookup_key())?;
        entry.identity.ptr_eq(body.identity()).then_some(entry)
    }

    /// The facts the checker set on node `id` of `body`, when it set any.
    pub(crate) fn node_facts(&self, body: &CheckedBody, id: NodeId) -> Option<&NodeFacts> {
        self.entry(body)?.facts.get(&id.index())
    }

    /// Whether node `id` of `body` lowers at type `Integer` (FR-093). Read
    /// from the table computed when the body was published; `false` for a
    /// body this accumulator never published.
    pub(crate) fn lowered_integer(&self, body: &CheckedBody, id: NodeId) -> bool {
        self.entry(body)
            .and_then(|entry| entry.lowered_integer.get(id.index()))
            .copied()
            .unwrap_or(false)
    }

    /// Set the facts of node `id` of `body`, replacing what it had.
    pub(crate) fn set_node_facts(&mut self, body: &CheckedBody, id: NodeId, facts: NodeFacts) {
        let Some(entry) = self.bodies.get_mut(&body.identity().lookup_key()) else {
            return;
        };
        if !entry.identity.ptr_eq(body.identity()) {
            return;
        }
        if facts.is_empty() {
            entry.facts.remove(&id.index());
        } else {
            entry.facts.insert(id.index(), facts);
        }
    }

    /// Publish `nodes` as a body owned by `identity`, writing `facts` and the
    /// body's lowering table. Reusing the identity of an earlier body is how
    /// a rebuild (population linking, relocation) keeps that body's facts.
    fn publish(
        &mut self,
        identity: BodyIdentity,
        nodes: Vec<Node>,
        facts: BTreeMap<usize, NodeFacts>,
    ) -> Option<CheckedBody> {
        let body = construct::checked_body(identity.clone(), nodes)?;
        let lowered_integer = lowered_integer_types(&body);
        self.bodies.insert(
            identity.lookup_key(),
            BodyEntry {
                identity,
                facts,
                lowered_integer,
            },
        );
        Some(body)
    }

    /// Rebuild `body` from `nodes` under the same identity, keeping its node
    /// facts and recomputing its lowering table. `None` for no nodes.
    pub(crate) fn rebuild(&mut self, body: &CheckedBody, nodes: Vec<Node>) -> Option<CheckedBody> {
        let facts = self
            .entry(body)
            .map(|entry| entry.facts.clone())
            .unwrap_or_default();
        self.publish(body.identity().clone(), nodes, facts)
    }
}

/// The nodes one typing pass builds as provider nodes, each pushed once a
/// node naming it as an operand is built, so each is stored after its
/// operands. Publishing mints the body's identity and writes the pushed
/// facts to the accumulator.
#[derive(Debug, Default)]
pub(crate) struct ProviderBodyBuilder {
    nodes: Vec<Node>,
    facts: BTreeMap<usize, NodeFacts>,
}

impl ProviderBodyBuilder {
    /// Store a node after every node pushed so far, and return its id.
    pub(crate) fn push(
        &mut self,
        kind: NodeKind<NodeId>,
        value_type: ValueType,
        location: Location,
        facts: NodeFacts,
    ) -> NodeId {
        let index = self.nodes.len();
        self.nodes.push(construct::node(kind, value_type, location));
        if !facts.is_empty() {
            self.facts.insert(index, facts);
        }
        construct::node_id(index)
    }

    /// The body whose root is the node last pushed; `None` when none was.
    pub(crate) fn finish_pushed(self, accumulator: &mut SourceFacts) -> Option<CheckedBody> {
        accumulator.publish(construct::body_identity(), self.nodes, self.facts)
    }

    /// The body whose root is the node described by the arguments, stored
    /// after every pushed node.
    pub(crate) fn finish(
        mut self,
        root: (NodeKind<NodeId>, ValueType, Location, NodeFacts),
        accumulator: &mut SourceFacts,
    ) -> CheckedBody {
        let (kind, value_type, location, facts) = root;
        self.push(kind, value_type, location, facts);
        self.finish_pushed(accumulator)
            .expect("a body holds the root just pushed")
    }
}

/// Compute integer lowering types once per body. Local reads may precede the
/// stored root of their bound value, so follow those dependencies with an
/// explicit stack rather than relying on arena order or host recursion.
fn lowered_integer_types(body: &CheckedBody) -> Vec<bool> {
    let len = body.len();
    let node = |index: usize| body.node(construct::node_id(index));
    let bindings: std::collections::HashMap<_, _> = (0..len)
        .filter_map(|index| match node(index).kind() {
            NodeKind::Let { slot, value, .. } => Some((*slot, *value)),
            _ => None,
        })
        .collect();
    let dependencies = |index: usize| -> Vec<NodeId> {
        let node = node(index);
        if !matches!(node.value_type(), ValueType::Int(_) | ValueType::Integer) {
            return Vec::new();
        }
        match node.kind() {
            NodeKind::Local(slot) => bindings.get(slot).copied().into_iter().collect(),
            NodeKind::If {
                then, otherwise, ..
            } => vec![*then, *otherwise],
            NodeKind::Let { body, .. } => vec![*body],
            NodeKind::Case { arms, .. } => arms.iter().map(|arm| arm.body).collect(),
            _ => Vec::new(),
        }
    };
    let mut found = vec![None; len];
    for start in 0..len {
        let mut pending = vec![(start, false)];
        while let Some((index, exit)) = pending.pop() {
            if found[index].is_some() {
                continue;
            }
            let children = dependencies(index);
            if exit {
                let node = node(index);
                found[index] = Some(
                    matches!(node.value_type(), ValueType::Integer)
                        || matches!(node.kind(), NodeKind::IntegerDivision { .. })
                        || children.iter().any(|id| found[id.index()] == Some(true)),
                );
            } else {
                pending.push((index, true));
                pending.extend(children.into_iter().map(|id| (id.index(), false)));
            }
        }
    }
    found
        .into_iter()
        .map(|value| value.unwrap_or(false))
        .collect()
}

#[cfg(test)]
mod tests {
    use filament_checked::node::CheckedLiteral;
    use filament_exact::Value;
    use filament_semantic_value::location::ExpressionOwner;
    use ix_trace_rs::trace;

    use super::*;

    fn root() -> Location {
        Location::root(ExpressionOwner::Expression)
    }

    fn literal() -> NodeKind<NodeId> {
        NodeKind::Literal(CheckedLiteral(Value::Boolean(true)))
    }

    fn annotated(annotation: ValueType) -> NodeFacts {
        NodeFacts {
            binder_annotation: Some(annotation),
            ..NodeFacts::default()
        }
    }

    fn two_node_body(accumulator: &mut SourceFacts) -> (CheckedBody, NodeId) {
        let mut builder = ProviderBodyBuilder::default();
        let first = builder.push(literal(), ValueType::Boolean, root(), NodeFacts::default());
        let body = builder.finish(
            (
                literal(),
                ValueType::Boolean,
                root(),
                annotated(ValueType::Integer),
            ),
            accumulator,
        );
        (body, first)
    }

    /// The accumulator finds a node's facts through a clone of the body and
    /// through a rebuild under the same identity, and answers nothing for a
    /// body it did not publish.
    #[trace("FR-400-AC-58")]
    #[test]
    fn facts_follow_the_body_identity_through_clone_and_rebuild() {
        let mut accumulator = SourceFacts::default();
        let (body, first) = two_node_body(&mut accumulator);
        let last = construct::node_id(1);

        assert!(accumulator.node_facts(&body, first).is_none());
        assert_eq!(
            accumulator.node_facts(&body, last),
            Some(&annotated(ValueType::Integer))
        );

        let clone = body.clone();
        assert!(clone.identity().ptr_eq(body.identity()));
        assert_eq!(
            accumulator.node_facts(&clone, last),
            accumulator.node_facts(&body, last)
        );

        let nodes = (0..body.len())
            .map(|index| {
                let node = body.node(construct::node_id(index));
                construct::node(
                    node.kind().clone(),
                    node.value_type().clone(),
                    Location::root(ExpressionOwner::Measure {
                        function: "f".to_owned(),
                        index: 0,
                    }),
                )
            })
            .collect();
        let relocated = accumulator.rebuild(&body, nodes).expect("a root");
        assert!(relocated.identity().ptr_eq(body.identity()));
        assert_eq!(
            accumulator.node_facts(&relocated, last),
            Some(&annotated(ValueType::Integer))
        );

        let mut other = SourceFacts::default();
        let (stranger, _) = two_node_body(&mut other);
        assert!(accumulator.node_facts(&stranger, last).is_none());
    }

    /// An integer-typed `let` whose bound value is `Integer` lowers at
    /// `Integer`, and the table is read, not recomputed, per node.
    #[trace("FR-400-AC-58")]
    #[test]
    fn the_lowering_table_is_written_once_when_the_body_is_published() {
        let mut accumulator = SourceFacts::default();
        let mut builder = ProviderBodyBuilder::default();
        let wide = builder.push(literal(), ValueType::Integer, root(), NodeFacts::default());
        let narrow = builder.push(literal(), ValueType::Boolean, root(), NodeFacts::default());
        let body = builder.finish(
            (
                NodeKind::Let {
                    slot: 0,
                    name: "x".to_owned(),
                    value: wide,
                    body: wide,
                },
                ValueType::Integer,
                root(),
                NodeFacts::default(),
            ),
            &mut accumulator,
        );
        assert!(accumulator.lowered_integer(&body, wide));
        assert!(!accumulator.lowered_integer(&body, narrow));
        assert!(accumulator.lowered_integer(&body, construct::node_id(2)));
    }
}
