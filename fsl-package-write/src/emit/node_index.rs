// SPDX-License-Identifier: AGPL-3.0-or-later
//! The position of a node id in the writer's growing graph, found without
//! reading the graph once for each lookup.

use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::Arc;

use filament_contract_model::{
    CheckedNodeId, CheckedNodePathSegment, CheckedSemanticNodeV2, CheckedSourceMapEntry,
    CheckedSourceRegion, CheckedTerm,
};
use ix_trace_rs::implements;

/// The positions of the nodes of one graph by id. The graph may grow at its
/// end between lookups; a node already read keeps its id and position.
#[derive(Default)]
pub(super) struct NodeIndex {
    /// Positions by the hash of their node's id, ascending.
    by_hash: HashMap<u64, Vec<usize>>,
    /// How many nodes `by_hash` covers.
    read: usize,
    /// The hash of each operand id met, by its allocation, which is held so
    /// that its address names no other id.
    operands: HashMap<*const CheckedNodeId, (Arc<CheckedNodeId>, u64)>,
}

impl NodeIndex {
    /// The position of the first of `nodes` whose id is `id`.
    #[implements("FR-258-AC-7")]
    pub(super) fn position(
        &mut self,
        nodes: &[CheckedSemanticNodeV2],
        id: &CheckedNodeId,
    ) -> Option<usize> {
        for (at, node) in nodes.iter().enumerate().skip(self.read) {
            step();
            let hash = self.hash(&node.node_id);
            self.by_hash.entry(hash).or_default().push(at);
        }
        self.read = nodes.len();
        let hash = self.hash(id);
        self.by_hash.get(&hash)?.iter().copied().find(|at| {
            step();
            nodes[*at].node_id == *id
        })
    }

    /// The structural hash of `id`: equal ids hash alike however their operands
    /// are shared. An operand allocation is hashed once, on an explicit stack.
    fn hash(&mut self, id: &CheckedNodeId) -> u64 {
        let mut pending: Vec<Arc<CheckedNodeId>> = self.unread_operands(id).collect();
        while let Some(operand) = pending.last().cloned() {
            let before = pending.len();
            pending.extend(self.unread_operands(&operand));
            if pending.len() == before {
                pending.pop();
                step();
                let hash = self.shallow_hash(&operand);
                self.operands
                    .insert(Arc::as_ptr(&operand), (operand, hash));
            }
        }
        self.shallow_hash(id)
    }

    /// The operands of `id` that have no hash yet.
    fn unread_operands<'i>(
        &'i self,
        id: &'i CheckedNodeId,
    ) -> impl Iterator<Item = Arc<CheckedNodeId>> + 'i {
        id.path.iter().filter_map(|segment| match segment {
            CheckedNodePathSegment::Node(operand)
                if !self.operands.contains_key(&Arc::as_ptr(operand)) =>
            {
                Some(Arc::clone(operand))
            }
            _ => None,
        })
    }

    /// The hash of `id`, whose operands all have one.
    fn shallow_hash(&self, id: &CheckedNodeId) -> u64 {
        let mut state = DefaultHasher::new();
        id.package.hash(&mut state);
        id.ordinal.hash(&mut state);
        for segment in &id.path {
            std::mem::discriminant(segment).hash(&mut state);
            match segment {
                CheckedNodePathSegment::Name(name) => name.hash(&mut state),
                CheckedNodePathSegment::Index(at) | CheckedNodePathSegment::Operand(at) => {
                    at.hash(&mut state);
                }
                CheckedNodePathSegment::Dependency { package, node } => {
                    package.hash(&mut state);
                    node.hash(&mut state);
                }
                CheckedNodePathSegment::Node(operand) => self
                    .operands
                    .get(&Arc::as_ptr(operand))
                    .map(|(_, hash)| *hash)
                    .hash(&mut state),
            }
        }
        state.finish()
    }
}

/// The graph a writing pass adds nodes to, with the index of its ids.
pub(super) struct WrittenGraph<'a> {
    nodes: &'a mut Vec<CheckedSemanticNodeV2>,
    source_map: &'a mut Vec<CheckedSourceMapEntry>,
    index: NodeIndex,
}

impl<'a> WrittenGraph<'a> {
    pub(super) fn new(
        nodes: &'a mut Vec<CheckedSemanticNodeV2>,
        source_map: &'a mut Vec<CheckedSourceMapEntry>,
    ) -> Self {
        Self {
            nodes,
            source_map,
            index: NodeIndex::default(),
        }
    }

    pub(super) fn nodes(&self) -> &[CheckedSemanticNodeV2] {
        self.nodes
    }

    pub(super) fn position(&mut self, id: &CheckedNodeId) -> Option<usize> {
        self.index.position(self.nodes, id)
    }

    pub(super) fn holds(&mut self, id: &CheckedNodeId) -> bool {
        self.position(id).is_some()
    }

    pub(super) fn node(&mut self, id: &CheckedNodeId) -> Option<&CheckedSemanticNodeV2> {
        let at = self.position(id)?;
        self.nodes.get(at)
    }

    /// Replace the body of the node `id`, and the dependencies it gives.
    /// `None` when the graph holds no such node.
    pub(super) fn set_body(&mut self, id: &CheckedNodeId, body: CheckedTerm) -> Option<()> {
        let at = self.position(id)?;
        let node = self.nodes.get_mut(at)?;
        node.dependencies = super::body_reference_targets(&body);
        node.body = body;
        Some(())
    }

    pub(super) fn push(&mut self, node: CheckedSemanticNodeV2, entry: CheckedSourceMapEntry) {
        self.source_map.push(entry);
        self.nodes.push(node);
    }

    /// Add the built-in scalar type node `id` of `form` with a `generated`
    /// source-map entry at `region`, unless the graph holds it already.
    pub(super) fn push_scalar_type(
        &mut self,
        id: &CheckedNodeId,
        form: &str,
        region: &CheckedSourceRegion,
    ) {
        if !self.holds(id) {
            super::push_scalar_type_unchecked(self.nodes, self.source_map, id, form, region);
        }
    }
}

#[cfg(not(test))]
fn step() {}

#[cfg(test)]
thread_local! {
    static STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn step() {
    STEPS.set(STEPS.get() + 1);
}

/// The nodes this thread's indexes hashed and compared since the last call.
#[cfg(test)]
pub(super) fn take_steps() -> u64 {
    STEPS.take()
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    fn id(name: &str, operand: Option<Arc<CheckedNodeId>>) -> CheckedNodeId {
        let mut path = vec![CheckedNodePathSegment::Name(name.into())];
        path.extend(operand.map(CheckedNodePathSegment::Node));
        CheckedNodeId {
            package: "pkg".into(),
            path,
            ordinal: 0,
        }
    }

    /// `levels` nested operands under `name`, in allocations of its own.
    fn nested(name: &str, levels: usize) -> CheckedNodeId {
        (0..levels).fold(id(name, None), |inner, _| id("step", Some(Arc::new(inner))))
    }

    fn node(node_id: CheckedNodeId) -> CheckedSemanticNodeV2 {
        CheckedSemanticNodeV2 {
            owner_model: None,
            check_mode: None,
            schema_version: "v2".into(),
            node_tag: "scalar_type".into(),
            semantic_form: "text".into(),
            semantic_type: node_id.clone(),
            node_id,
            dependencies: Vec::new(),
            occurrences: Vec::new(),
            recursion_group: None,
            declaration: None,
            owner: None,
            body: CheckedTerm::Aggregate {
                members: Vec::new(),
                temporal_profile: None,
            },
        }
    }

    /// FR-258-AC-7: a lookup answers as a scan of the graph does, for ids
    /// that share no allocation, for repeated ids and for nodes added after an
    /// earlier lookup, and each node is read once.
    #[trace("TC-725", "FR-258-AC-7")]
    #[test]
    fn a_lookup_answers_as_a_scan_does_and_reads_each_node_once() {
        let names = ["a", "b", "a", "c"];
        let mut nodes: Vec<_> = names.iter().map(|name| node(nested(name, 3))).collect();
        let mut index = NodeIndex::default();
        let scan = |nodes: &[CheckedSemanticNodeV2], id: &CheckedNodeId| {
            nodes.iter().position(|node| node.node_id == *id)
        };
        for name in ["a", "b", "c", "d"] {
            for levels in [2, 3] {
                let id = nested(name, levels);
                assert_eq!(index.position(&nodes, &id), scan(&nodes, &id), "{name}");
            }
        }
        nodes.push(node(nested("d", 3)));
        assert_eq!(index.position(&nodes, &nested("d", 3)), Some(4));

        let steps = |count: usize| {
            let nodes: Vec<_> = (0..count)
                .map(|at| node(id(&format!("n{at}"), None)))
                .collect();
            let mut index = NodeIndex::default();
            let _ = take_steps();
            for (at, node) in nodes.iter().enumerate() {
                assert_eq!(index.position(&nodes, &node.node_id), Some(at));
            }
            take_steps()
        };
        assert_eq!((steps(500), steps(1000)), (1000, 2000));
    }
}
