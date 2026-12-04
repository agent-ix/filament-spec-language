// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 EN-1: iterative SCC decomposition over the actual retained edges.

use super::{ProductStateId, RetainedGraph};

/// One strongly connected component of a retained graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Component {
    /// Member handles in ascending discovery order.
    pub states: Vec<ProductStateId>,
    /// More than one member or a retained self edge (parallel edges allowed).
    pub cyclic: bool,
}

/// The group each node belongs to, and the number of groups. Groups are
/// numbered in reverse finish order of the first depth-first pass.
struct Decomposition {
    membership: Vec<usize>,
    count: usize,
}

/// Two iterative Kosaraju passes over `count` nodes in O(V + E) time and
/// storage and no recursive call stack. `successor(node, n)` is the `n`th
/// outgoing target of `node` in edge order, `None` past the last one. This is
/// the one SCC kernel: retained graphs and the untimed EN-5 product use it.
fn decompose(count: usize, successor: impl Fn(usize, usize) -> Option<usize>) -> Decomposition {
    let mut visited = vec![false; count];
    let mut finished = Vec::with_capacity(count);
    for root in 0..count {
        if visited[root] {
            continue;
        }
        visited[root] = true;
        let mut stack = vec![(root, 0)];
        while let Some((node, next)) = stack.last_mut() {
            if let Some(target) = successor(*node, *next) {
                *next += 1;
                if !visited[target] {
                    visited[target] = true;
                    stack.push((target, 0));
                }
            } else {
                finished.push(*node);
                stack.pop();
            }
        }
    }
    let mut incoming = vec![Vec::new(); count];
    for node in 0..count {
        let mut next = 0;
        while let Some(target) = successor(node, next) {
            incoming[target].push(node);
            next += 1;
        }
    }
    visited.fill(false);
    let mut membership = vec![0; count];
    let mut groups = 0;
    for root in finished.into_iter().rev() {
        if visited[root] {
            continue;
        }
        let mut stack = vec![root];
        visited[root] = true;
        while let Some(node) = stack.pop() {
            membership[node] = groups;
            for &source in &incoming[node] {
                if !visited[source] {
                    visited[source] = true;
                    stack.push(source);
                }
            }
        }
        groups += 1;
    }
    Decomposition {
        membership,
        count: groups,
    }
}

/// The components of a finite successor relation over `0..count`, in
/// reverse finish order of the first depth-first pass (a topological order of
/// the condensation), each with its members in ascending order.
pub(crate) fn component_groups(
    count: usize,
    successor: impl Fn(usize, usize) -> Option<usize>,
) -> Vec<Vec<usize>> {
    let Decomposition { membership, count } = decompose(count, successor);
    let mut groups = vec![Vec::new(); count];
    for (node, group) in membership.into_iter().enumerate() {
        groups[group].push(node);
    }
    groups
}

impl<S, T, F, R> RetainedGraph<S, T, F, R> {
    /// Decompose all retained states, including disconnected and frontier states.
    ///
    /// Components are enumerated by their first discovered
    /// member, as EN-1 requires; this is not certificate topological ordering.
    /// A partial graph's components describe only its retained edges.
    pub fn components(&self) -> Vec<Component> {
        let Decomposition { membership, count } = decompose(self.states.len(), |node, next| {
            // All indices are constructed privately from admitted endpoints.
            self.outgoing[node]
                .get(next)
                .map(|edge| self.edges[*edge].target.0)
        });
        // A discovery-order scan orders both components and their members
        // without a comparison sort, preserving the linear SCC bound.
        let mut slots = vec![None; count];
        let mut components: Vec<Component> = Vec::with_capacity(count);
        for (node, group) in membership.into_iter().enumerate() {
            let slot = *slots[group].get_or_insert_with(|| {
                components.push(Component {
                    states: Vec::new(),
                    cyclic: false,
                });
                components.len() - 1
            });
            components[slot].states.push(ProductStateId(node));
            components[slot].cyclic |= components[slot].states.len() > 1
                || self.outgoing[node]
                    .iter()
                    .any(|edge| self.edges[*edge].target.0 == node);
        }
        components
    }
}

#[cfg(test)]
mod tests {
    use super::component_groups;

    /// The kernel orders components by reverse finish of the first pass and
    /// keeps isolated, self-looping and parallel-edge nodes. FR-126 states the
    /// EN-1 ordering as a SHALL without an acceptance criterion, so no tag.
    #[test]
    fn component_groups_follow_reverse_finish_order() {
        let adjacency: Vec<Vec<usize>> =
            vec![vec![1], vec![0, 2, 2], vec![3], vec![2], vec![], vec![5]];
        let groups = component_groups(adjacency.len(), |node, next| {
            adjacency[node].get(next).copied()
        });
        assert_eq!(groups, vec![vec![5], vec![4], vec![0, 1], vec![2, 3]]);
    }
}
