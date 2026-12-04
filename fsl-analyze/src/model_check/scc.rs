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
///
/// `work` is charged once per root considered and per stack step of each
/// pass, and once per predecessor examined in the second pass; the first
/// refusal ends the decomposition and is returned.
fn decompose<E>(
    count: usize,
    successor: impl Fn(usize, usize) -> Option<usize>,
    work: &mut impl FnMut() -> Result<(), E>,
) -> Result<Decomposition, E> {
    let mut visited = vec![false; count];
    let mut finished = Vec::with_capacity(count);
    for root in 0..count {
        work()?;
        if visited[root] {
            continue;
        }
        visited[root] = true;
        let mut stack = vec![(root, 0)];
        while let Some((node, next)) = stack.last_mut() {
            work()?;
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
        work()?;
        if visited[root] {
            continue;
        }
        let mut stack = vec![root];
        visited[root] = true;
        while let Some(node) = stack.pop() {
            work()?;
            membership[node] = groups;
            for &source in &incoming[node] {
                work()?;
                if !visited[source] {
                    visited[source] = true;
                    stack.push(source);
                }
            }
        }
        groups += 1;
    }
    Ok(Decomposition {
        membership,
        count: groups,
    })
}

fn grouped(Decomposition { membership, count }: Decomposition) -> Vec<Vec<usize>> {
    let mut groups = vec![Vec::new(); count];
    for (node, group) in membership.into_iter().enumerate() {
        groups[group].push(node);
    }
    groups
}

/// The components of a finite successor relation over `0..count`, in
/// reverse finish order of the first depth-first pass (a topological order of
/// the condensation), each with its members in ascending order.
pub(crate) fn component_groups(
    count: usize,
    successor: impl Fn(usize, usize) -> Option<usize>,
) -> Vec<Vec<usize>> {
    match try_component_groups(count, successor, &mut || {
        Ok::<(), std::convert::Infallible>(())
    }) {
        Ok(groups) => groups,
        Err(never) => match never {},
    }
}

/// [`component_groups`] under a work meter: `work` is charged as described on
/// the kernel and its first refusal is returned, so a restricted or budgeted
/// caller (a policy's bottom components, an end-component refinement) uses
/// this one kernel too.
///
/// # Errors
///
/// The first error `work` returns.
pub(crate) fn try_component_groups<E>(
    count: usize,
    successor: impl Fn(usize, usize) -> Option<usize>,
    work: &mut impl FnMut() -> Result<(), E>,
) -> Result<Vec<Vec<usize>>, E> {
    decompose(count, successor, work).map(grouped)
}

impl<S, T, F, R> RetainedGraph<S, T, F, R> {
    /// Decompose all retained states, including disconnected and frontier states.
    ///
    /// Components are enumerated by their first discovered
    /// member, as EN-1 requires; this is not certificate topological ordering.
    /// A partial graph's components describe only its retained edges.
    pub fn components(&self) -> Vec<Component> {
        let Ok(Decomposition { membership, count }) = decompose(
            self.states.len(),
            |node, next| {
                // All indices are constructed privately from admitted endpoints.
                self.outgoing[node]
                    .get(next)
                    .map(|edge| self.edges[*edge].target.0)
            },
            &mut || Ok::<(), std::convert::Infallible>(()),
        );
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

#[cfg(test)]
mod kernel_properties {
    use super::{component_groups, try_component_groups};

    /// A small deterministic generator, so each case is reproducible.
    fn next(state: &mut u64) -> u64 {
        *state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *state >> 33
    }

    fn graph(seed: u64) -> Vec<Vec<usize>> {
        let mut state = seed;
        let count = usize::try_from(next(&mut state) % 9).unwrap_or(0) + 1;
        (0..count)
            .map(|_| {
                let degree = usize::try_from(next(&mut state) % 4).unwrap_or(0);
                (0..degree)
                    .map(|_| usize::try_from(next(&mut state)).unwrap_or(0) % count)
                    .collect()
            })
            .collect()
    }

    /// Reachability by repeated relaxation: the reference the kernel is
    /// checked against, independent of any depth-first pass.
    fn reach(adjacency: &[Vec<usize>]) -> Vec<Vec<bool>> {
        let count = adjacency.len();
        let mut reach = vec![vec![false; count]; count];
        for (from, targets) in adjacency.iter().enumerate() {
            reach[from][from] = true;
            for to in targets {
                reach[from][*to] = true;
            }
        }
        for via in 0..count {
            for from in 0..count {
                for to in 0..count {
                    if reach[from][via] && reach[via][to] {
                        reach[from][to] = true;
                    }
                }
            }
        }
        reach
    }

    /// Components are exactly the classes of mutual reachability, members
    /// ascend, components come in a topological order of the condensation
    /// (sources first), and the work charged is the documented count: 4 per
    /// node (root of each pass, one pop in each) plus 2 per edge.
    #[test]
    fn kernel_matches_mutual_reachability_order_and_work() {
        for seed in 0..400 {
            let adjacency = graph(seed);
            let count = adjacency.len();
            let edges: usize = adjacency.iter().map(Vec::len).sum();
            let mut charged = 0_usize;
            let groups = try_component_groups(
                count,
                |node, next| adjacency[node].get(next).copied(),
                &mut || {
                    charged += 1;
                    Ok::<(), ()>(())
                },
            )
            .unwrap();
            assert_eq!(
                groups,
                component_groups(count, |node, next| adjacency[node].get(next).copied())
            );
            assert_eq!(charged, 4 * count + 2 * edges, "seed {seed}");
            let reach = reach(&adjacency);
            let mut at = vec![usize::MAX; count];
            for (index, group) in groups.iter().enumerate() {
                assert!(
                    group.windows(2).all(|pair| pair[0] < pair[1]),
                    "seed {seed}"
                );
                for node in group {
                    assert_eq!(at[*node], usize::MAX, "seed {seed}");
                    at[*node] = index;
                }
            }
            for a in 0..count {
                for b in 0..count {
                    assert_eq!(
                        at[a] == at[b],
                        reach[a][b] && reach[b][a],
                        "seed {seed}: {a} {b}"
                    );
                    if at[a] != at[b] && reach[a][b] {
                        assert!(at[a] < at[b], "seed {seed}: order of {a} and {b}");
                    }
                }
            }
        }
    }

    /// The first refusal of the meter is the kernel's result, at any charge.
    #[test]
    fn kernel_returns_the_first_work_refusal() {
        let adjacency = vec![vec![1], vec![0, 2], vec![]];
        for stop in 1..=4 * 3 + 2 * 3 {
            let mut charged = 0_usize;
            let result = try_component_groups(
                3,
                |node, next| adjacency[node].get(next).copied(),
                &mut || {
                    charged += 1;
                    if charged == stop {
                        Err(stop)
                    } else {
                        Ok(())
                    }
                },
            );
            assert_eq!(result, Err(stop));
            assert_eq!(charged, stop, "nothing is charged after a refusal");
        }
    }
}
