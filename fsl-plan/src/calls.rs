// SPDX-License-Identifier: AGPL-3.0-or-later
//! Call groups and native call height.

use std::collections::{HashMap, HashSet};

use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

/// The calling convention selected for a checked call edge.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CallKind {
    /// Make a native call and receive its result on the native stack.
    Native,
    /// Save the resume state in a heap activation and use a native tail call.
    Activation,
}

/// The SCC and acyclic call height of each reachable function.
pub struct CallGraph {
    groups: HashMap<usize, usize>,
    height: Vec<usize>,
}

impl CallGraph {
    /// Classify the graph of reachable calls. Each key and edge refers to a
    /// checked function index. A callee absent from the map has no known
    /// outgoing calls.
    #[must_use]
    #[implements("FR-1056-AC-2")]
    pub fn new(edges: &HashMap<usize, Vec<usize>>) -> Self {
        let (finish, reverse) = finish_order(edges);
        let (groups, members) = components(finish, &reverse);
        let mut height = vec![0; members.len()];
        // Kosaraju discovers components in caller-first order. Work back
        // from the leaves so every outgoing inter-group edge is settled.
        for (group, members) in members.into_iter().enumerate().rev() {
            height[group] = members
                .iter()
                .flat_map(|member| edges.get(member).into_iter().flatten())
                .filter_map(|callee| groups.get(callee).copied())
                .filter(|callee| *callee != group)
                .map(|callee| height[callee] + 1)
                .max()
                .unwrap_or(0);
        }
        Self { groups, height }
    }

    /// Whether the edge stays in a recursive group or crosses the permitted
    /// native call height. A clause body has no caller function index.
    #[must_use]
    #[implements("FR-1056-AC-2")]
    pub fn kind(&self, caller: Option<usize>, callee: usize) -> CallKind {
        let Some(&callee_group) = self.groups.get(&callee) else {
            return CallKind::Native;
        };
        if caller.and_then(|caller| self.groups.get(&caller)).copied() == Some(callee_group)
            || self.height[callee_group] >= 64
        {
            CallKind::Activation
        } else {
            CallKind::Native
        }
    }
}

fn finish_order(edges: &HashMap<usize, Vec<usize>>) -> (Vec<usize>, HashMap<usize, Vec<usize>>) {
    let mut visited = HashSet::new();
    let mut finish = Vec::with_capacity(edges.len());
    let mut reverse = HashMap::<_, Vec<_>>::new();
    let mut stack = Vec::new();
    for &root in edges.keys() {
        if !visited.insert(root) {
            continue;
        }
        stack.push((root, 0));
        while let Some((node, next)) = stack.last_mut() {
            if let Some(&callee) = edges.get(node).and_then(|edges| edges.get(*next)) {
                *next += 1;
                reverse.entry(callee).or_default().push(*node);
                if visited.insert(callee) {
                    stack.push((callee, 0));
                }
            } else if let Some((node, _)) = stack.pop() {
                finish.push(node);
            }
        }
    }
    (finish, reverse)
}

fn components(
    finish: Vec<usize>,
    reverse: &HashMap<usize, Vec<usize>>,
) -> (HashMap<usize, usize>, Vec<Vec<usize>>) {
    let mut groups = HashMap::new();
    let mut members = Vec::new();
    let mut pending = Vec::new();
    for root in finish.into_iter().rev() {
        let group = members.len();
        let std::collections::hash_map::Entry::Vacant(root_entry) = groups.entry(root) else {
            continue;
        };
        root_entry.insert(group);
        let mut current = Vec::new();
        pending.push(root);
        while let Some(member) = pending.pop() {
            current.push(member);
            for &caller in reverse.get(&member).into_iter().flatten() {
                if let std::collections::hash_map::Entry::Vacant(entry) = groups.entry(caller) {
                    entry.insert(group);
                    pending.push(caller);
                }
            }
        }
        members.push(current);
    }
    (groups, members)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1056-AC-2")]
    fn call_height_counts_edges_between_groups() {
        let mut edges: HashMap<_, _> = (0..15_000).map(|i| (i, vec![i + 1])).collect();
        edges.insert(15_000, vec![15_001]);
        edges.insert(15_001, vec![15_000]);
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || {
                let graph = CallGraph::new(&edges);
                assert_eq!(graph.kind(Some(14_935), 14_936), CallKind::Activation);
                assert_eq!(graph.kind(Some(14_936), 14_937), CallKind::Native);
                assert_eq!(graph.kind(Some(14_999), 15_000), CallKind::Native);
                assert_eq!(graph.kind(Some(15_000), 15_001), CallKind::Activation);
                assert_eq!(graph.kind(Some(15_001), 15_000), CallKind::Activation);
            })
            .expect("start the small-stack compiler thread")
            .join()
            .expect("the call graph walk completes");
    }
}
