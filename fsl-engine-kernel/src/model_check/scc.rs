// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 EN-1: the one iterative SCC decomposition of `fsl-analyze`.

use ix_trace_rs::implements;

/// What one caller of the kernel charges, admits and collects.
///
/// [`walk_components`] calls these in a fixed order. A caller that admits storage relies
/// on that order and on the element types of the kernel's collections: the
/// visited flags are `bool`, the first-pass frames `(usize, usize)`, the
/// finish order and second-pass stacks `usize`, and the reverse table
/// `Vec<usize>`.
pub(crate) trait Walk {
    /// The refusal that ends the walk.
    type Error;

    /// A root considered or a stack step in the first pass, a source taken up
    /// while the reverse edges are built, and a root considered or a node
    /// taken from the stack in the second pass.
    fn node(&mut self) -> Result<(), Self::Error>;

    /// An edge read while the reverse edges are built, and a reverse edge read
    /// in the second pass.
    fn edge(&mut self) -> Result<(), Self::Error>;

    /// Whether an edge to `node` is followed.
    fn contains(&mut self, _node: usize) -> bool {
        true
    }

    /// An empty collection with room for `count` values.
    fn buffer<T>(&mut self, count: usize) -> Result<Vec<T>, Self::Error> {
        Ok(Vec::with_capacity(count))
    }

    /// Room for `more` values before they are pushed onto `values`.
    fn reserve<T>(&mut self, _values: &mut Vec<T>, _more: usize) -> Result<(), Self::Error> {
        Ok(())
    }

    /// `units` slots about to be filled at once.
    fn bulk(&mut self, _units: usize) -> Result<(), Self::Error> {
        Ok(())
    }

    /// `node` belongs to the open component, in the order the second pass
    /// takes nodes.
    fn member(&mut self, node: usize) -> Result<(), Self::Error>;

    /// The open component has all its members.
    fn close(&mut self) -> Result<(), Self::Error>;
}

/// Two iterative Kosaraju passes over the nodes `roots` of `0..count`, in
/// O(V + E) time and storage and with no recursive call stack.
/// `successor(node, n)` is the `n`th outgoing target of `node` in edge order,
/// `None` past the last one. Components are closed in reverse finish order of
/// the first pass, a topological order of the condensation.
///
/// Every refusal of `hooks` ends the walk and is returned.
#[implements("FR-203-AC-41")]
pub(crate) fn walk_components<W: Walk>(
    count: usize,
    roots: impl Iterator<Item = usize> + Clone,
    successor: impl Fn(usize, usize) -> Option<usize>,
    hooks: &mut W,
) -> Result<(), W::Error> {
    let mut visited = hooks.buffer::<bool>(count)?;
    hooks.bulk(count)?;
    visited.resize(count, false);
    let mut finished = Vec::new();
    for root in roots.clone() {
        hooks.node()?;
        if visited[root] {
            continue;
        }
        let mut stack = hooks.buffer::<(usize, usize)>(1)?;
        visited[root] = true;
        stack.push((root, 0));
        while let Some((node, next)) = stack.last_mut() {
            hooks.node()?;
            let node = *node;
            if let Some(target) = successor(node, *next) {
                *next += 1;
                if hooks.contains(target) && !visited[target] {
                    hooks.reserve(&mut stack, 1)?;
                    visited[target] = true;
                    stack.push((target, 0));
                }
            } else {
                stack.pop();
                hooks.reserve(&mut finished, 1)?;
                finished.push(node);
            }
        }
    }
    let mut incoming = hooks.buffer::<Vec<usize>>(count)?;
    hooks.bulk(count)?;
    incoming.resize_with(count, Vec::new);
    for source in roots {
        hooks.node()?;
        let mut next = 0;
        while let Some(target) = successor(source, next) {
            hooks.edge()?;
            if hooks.contains(target) {
                hooks.reserve(&mut incoming[target], 1)?;
                incoming[target].push(source);
            }
            next += 1;
        }
    }
    hooks.bulk(visited.len())?;
    visited.fill(false);
    for root in finished.into_iter().rev() {
        hooks.node()?;
        if visited[root] {
            continue;
        }
        let mut stack = hooks.buffer::<usize>(1)?;
        stack.push(root);
        visited[root] = true;
        while let Some(node) = stack.pop() {
            hooks.node()?;
            hooks.member(node)?;
            for &source in &incoming[node] {
                hooks.edge()?;
                if !visited[source] {
                    hooks.reserve(&mut stack, 1)?;
                    visited[source] = true;
                    stack.push(source);
                }
            }
        }
        hooks.close()?;
    }
    Ok(())
}

/// The group of each node, under a work meter.
struct Grouping<'w, W> {
    work: &'w mut W,
    membership: Vec<usize>,
    count: usize,
}

impl<E, W: FnMut() -> Result<(), E>> Walk for Grouping<'_, W> {
    type Error = E;

    fn node(&mut self) -> Result<(), E> {
        (self.work)()
    }

    fn edge(&mut self) -> Result<(), E> {
        (self.work)()
    }

    fn member(&mut self, node: usize) -> Result<(), E> {
        self.membership[node] = self.count;
        Ok(())
    }

    fn close(&mut self) -> Result<(), E> {
        self.count += 1;
        Ok(())
    }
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

/// [`component_groups`] under a work meter, so a restricted or budgeted
/// caller (a policy's bottom components, an end-component refinement) uses
/// this one kernel too.
///
/// Over `V` nodes and `E` edges, `work` is called `6V + 3E` times, each before
/// its work: once per root considered and per stack step of the first pass
/// (`2V + E`); once per node and per edge while the reverse edges are built
/// (`V + E`); once per root considered, per node taken from the stack and per
/// reverse edge read in the second pass (`2V + E`); and once per node placed
/// in its component (`V`). A caller that polls cancellation in `work` polls it
/// in every phase.
///
/// # Errors
///
/// The first error `work` returns.
#[implements("FR-203-AC-41")]
pub(crate) fn try_component_groups<E>(
    count: usize,
    successor: impl Fn(usize, usize) -> Option<usize>,
    work: &mut impl FnMut() -> Result<(), E>,
) -> Result<Vec<Vec<usize>>, E> {
    let mut grouping = Grouping {
        work,
        membership: vec![0; count],
        count: 0,
    };
    walk_components(count, 0..count, successor, &mut grouping)?;
    let mut groups = vec![Vec::new(); grouping.count];
    for (node, group) in grouping.membership.into_iter().enumerate() {
        (grouping.work)()?;
        groups[group].push(node);
    }
    Ok(groups)
}

/// Components with their members as the second pass takes them.
#[derive(Default)]
struct Visits {
    open: Vec<usize>,
    closed: Vec<Vec<usize>>,
}

impl Walk for Visits {
    type Error = std::convert::Infallible;

    fn node(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }

    fn edge(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }

    fn member(&mut self, node: usize) -> Result<(), Self::Error> {
        self.open.push(node);
        Ok(())
    }

    fn close(&mut self) -> Result<(), Self::Error> {
        self.closed.push(std::mem::take(&mut self.open));
        Ok(())
    }
}

/// The components of [`component_groups`], each with its members in the order
/// the second depth-first pass takes them. A `unique path` certificate records
/// a position per member in this order.
pub(crate) fn component_visits(
    count: usize,
    successor: impl Fn(usize, usize) -> Option<usize>,
) -> Vec<Vec<usize>> {
    let mut visits = Visits::default();
    match walk_components(count, 0..count, successor, &mut visits) {
        Ok(()) => visits.closed,
        Err(never) => match never {},
    }
}

#[cfg(test)]
mod guard;

#[cfg(test)]
mod tests {
    use super::{component_groups, component_visits};

    /// `component_groups` over an adjacency list.
    fn groups(adjacency: &[Vec<usize>]) -> Vec<Vec<usize>> {
        component_groups(adjacency.len(), |node, next| {
            adjacency[node].get(next).copied()
        })
    }

    /// The kernel orders components by reverse finish of the first pass and
    /// keeps isolated, self-looping and parallel-edge nodes. FR-126 states the
    /// EN-1 ordering as a SHALL without an acceptance criterion, so no tag.
    #[test]
    fn component_groups_follow_reverse_finish_order() {
        let adjacency: Vec<Vec<usize>> =
            vec![vec![1], vec![0, 2, 2], vec![3], vec![2], vec![], vec![5]];
        assert_eq!(
            groups(&adjacency),
            vec![vec![5], vec![4], vec![0, 1], vec![2, 3]]
        );
        assert_eq!(groups(&[]), Vec::<Vec<usize>>::new());
    }

    /// Disconnected cycles, a self-loop, parallel edges and isolated nodes.
    #[test]
    fn components_include_disconnected_cycles_self_loops_parallel_edges_and_isolates() {
        let adjacency: Vec<Vec<usize>> = vec![
            vec![1],
            vec![0, 2],
            vec![3, 3],
            vec![2, 4],
            vec![4],
            vec![],
            vec![7],
            vec![6],
            vec![],
            vec![],
        ];
        let mut found = groups(&adjacency);
        found.sort();
        assert_eq!(
            found,
            vec![
                vec![0, 1],
                vec![2, 3],
                vec![4],
                vec![5],
                vec![6, 7],
                vec![8],
                vec![9]
            ]
        );
    }

    /// Detects recursion in the kernel.
    #[test]
    fn a_deep_chain_and_cycle_decompose_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut adjacency: Vec<Vec<usize>> =
                    (1..=30_000).map(|target| vec![target]).collect();
                adjacency.push(Vec::new());
                let chain = groups(&adjacency);
                assert_eq!(
                    chain,
                    (0..=30_000).map(|node| vec![node]).collect::<Vec<_>>()
                );
                adjacency[30_000].push(0);
                assert_eq!(groups(&adjacency), vec![(0..=30_000).collect::<Vec<_>>()]);
            })
            .expect("a thread starts")
            .join()
            .expect("the walk does not overflow");
    }

    /// An independent transitive-closure oracle over every three-node directed
    /// graph, including edges into a previously finished component.
    #[test]
    fn component_partition_agrees_with_mutual_reachability_on_all_three_node_graphs() {
        for mask in 0u16..512 {
            let adjacency: Vec<Vec<usize>> = (0..3)
                .map(|source| {
                    (0..3)
                        .filter(|target| mask & (1 << (source * 3 + target)) != 0)
                        .collect()
                })
                .collect();
            let mut reachable = [[false; 3]; 3];
            for (source, row) in reachable.iter_mut().enumerate() {
                row[source] = true;
                for target in &adjacency[source] {
                    row[*target] = true;
                }
            }
            for via in 0..3 {
                for source in 0..3 {
                    for target in 0..3 {
                        reachable[source][target] |=
                            reachable[source][via] && reachable[via][target];
                    }
                }
            }
            let found = groups(&adjacency);
            let visits = component_visits(adjacency.len(), |node, next| {
                adjacency[node].get(next).copied()
            });
            let sorted: Vec<Vec<usize>> = visits
                .into_iter()
                .map(|mut component| {
                    component.sort_unstable();
                    component
                })
                .collect();
            assert_eq!(sorted, found, "mask={mask}");
            for (source, row) in reachable.iter().enumerate() {
                for (target, forward) in row.iter().enumerate() {
                    assert_eq!(
                        found
                            .iter()
                            .any(|group| group.contains(&source) && group.contains(&target)),
                        *forward && reachable[target][source],
                        "mask={mask}, {source}->{target}"
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod kernel_properties {
    use super::{component_groups, try_component_groups};
    use ix_trace_rs::trace;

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
    /// (sources first), and the work charged is the documented count: 6 per
    /// node (root and pop of each pass, one reverse source, one placement)
    /// plus 3 per edge.
    #[trace("FR-203-AC-41")]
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
            assert_eq!(charged, 6 * count + 3 * edges, "seed {seed}");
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
    #[trace("FR-203-AC-41")]
    #[test]
    fn kernel_returns_the_first_work_refusal() {
        let adjacency = vec![vec![1], vec![0, 2], vec![]];
        for stop in 1..=6 * 3 + 3 * 3 {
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
