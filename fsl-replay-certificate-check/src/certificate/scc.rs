// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-339 (ADR-018 PC-4, ADR-019 AM-7): the components of the component
//! certificate EN-1 returns with a liveness (TP-4) proof, and the core's
//! check of them over the product graph the checker recomputed.
//!
//! [`check_partition`] reads the certificate's [`Component`]s against a
//! [`ProductGraph`]: the reached product states of the closure, every edge
//! the checker computed between them, each state's FR-120 enabled set, and
//! the acceptance sets of the negated formula's generalized Büchi automaton.
//! It never trusts the engine's SCC search. It accepts exactly when:
//!
//! - the components partition the reached states (`NotPartition`);
//! - no computed edge goes from a component to an earlier one
//!   (`BackwardEdge`), so every cycle lies inside one component;
//! - every component's witness holds (`WitnessFails`): `Trivial` is one
//!   state with no edge to itself; `MissingAcceptance{set}` has no state in
//!   that acceptance set; `UnfairWeak{constraint}` names an enablement weak
//!   constraint enabled at every state and taken by no edge inside the
//!   component; `UnfairVisibility{constraints, sub}` names visibility
//!   constraints (ADR-025 MF-2) each loaded by an edge inside the component
//!   and taken by none, and `sub` partitions the component's states over the
//!   subgraph without the edges that load any of them; `UnfairStrong
//!   {constraints, sub}` names strong constraints none of which an edge
//!   inside the component takes, and `sub` partitions exactly the
//!   component's states at which none of them is enabled. A `sub` level is
//!   checked under the same rules over its parent's subgraph: an edge a
//!   visibility refinement removed is in no rule below it.
//!
//! So an accepted partition proves that no fair accepting cycle exists.
//!
//! The rules run in that order over one level of components: the whole
//! partition, then every edge, then each witness in listed order. The `sub`
//! levels of refining witnesses are checked after their level, depth
//! first in listed order, with an explicit stack, so a deep certificate
//! cannot overflow the call stack. The first failed rule is the rejection:
//! a duplicated, foreign or uncovered state is the `NotPartition` locus (an
//! uncovered one is the least, by [`ProductStateRef`] order), a backward
//! edge's source state the `BackwardEdge` locus, and a component's first
//! listed state its `WitnessFails` locus. An empty component, which has no
//! state of its own, rejects `NotPartition` at the first state of the
//! component it refines, or at the least reached state at the top level.
//!
//! The check materializes no state, edge or automaton state, and it counts
//! no stage limit: the existing limits (states, transitions, automaton states)
//! bound materialization, which the product graph's construction already
//! counted. FR-339 Behavior says partition and fairness work also counts
//! them; that sentence and this decision disagree. Work here is linear in
//! the certificate's size per nesting level and is stopped by the route's
//! cancellation instead. It polls the context per component, per listed state, per
//! computed edge read and per state of a witness's enabledness or quiet-set
//! read. `MissingAcceptance`'s set comparison and a state with no out-edge
//! are not polled; both are bounded by the states already polled. A
//! cancellation stops the check with `Stopped(Cancelled)`, which is never an
//! acceptance.

use std::collections::{BTreeMap, BTreeSet};

use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{
    Constraint, Edge, EdgeLabel, FairnessError, Identity, Obligation, Strength, Vertex,
};
use ix_trace_rs::implements;

use crate::certificate::fairness::{edge_is_live, is_enabled_in, is_owed_by, is_taken_by};

use crate::certificate::closure::{CertificateRejection, TemporalCertificateCheck};
use crate::certificate::{CertificateLocus, CertificateRule};
use fsl_replay_base::proof_result::proof_certificate::ProductStateRef;
pub(crate) use fsl_replay_base::proof_result::proof_certificate::{
    Component, ComponentCertificate, ComponentWitness,
};

/// Which pass of the component traversal a step belongs to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ComponentPass {
    /// The first, finishing-order depth-first search.
    Order,
    /// Component assignment over predecessors and the closedness check.
    Assign,
}

/// A point during the shared iterative SCC traversals at which callers may
/// retain their own stage count or cancellation poll.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ComponentVisit {
    /// A root considered by the finishing-order pass.
    OrderRoot,
    /// A stack frame visited by the finishing-order pass.
    OrderStep,
    /// A node first discovered by the finishing-order pass.
    OrderNode,
    /// A root considered by reverse component assignment.
    AssignmentRoot,
    /// A node removed from the reverse traversal stack.
    AssignmentNode,
    /// A predecessor edge read during reverse component assignment.
    AssignmentEdge,
    /// A stack frame visited by iterative Tarjan traversal.
    TarjanStep,
}

/// Iterative finishing-order and reverse-assignment passes over the caller's
/// adjacency. The caller supplies the original count or cancellation operation;
/// probability closedness retains its separate successor-edge pass.
#[allow(clippy::type_complexity)]
#[implements("FR-921-AC-23")]
pub(crate) fn component_assignment<E>(
    edges: &[Vec<usize>],
    reverse: &[Vec<usize>],
    selected: Option<&[bool]>,
    tick: &mut impl FnMut(ComponentPass) -> Result<(), E>,
    malformed: impl Fn() -> E,
) -> Result<(Vec<usize>, Vec<Vec<usize>>), E> {
    component_assignment_entered(edges, reverse, selected, tick, &mut |_| Ok(()), malformed)
}

/// Iterative Kosaraju assignment with the caller's own count at the original
/// traversal points. The assignment and component ordering match
/// [`component_assignment`].
#[implements("FR-921-AC-23")]
pub(crate) fn component_assignment_with_visits<E>(
    edges: &[Vec<usize>],
    reverse: &[Vec<usize>],
    selected: Option<&[bool]>,
    visit: &mut impl FnMut(ComponentVisit) -> Result<(), E>,
    malformed: impl Fn() -> E,
) -> Result<(Vec<usize>, Vec<Vec<usize>>), E> {
    component_assignment_impl(edges, reverse, selected, visit, &mut |_| Ok(()), malformed)
}

#[implements("FR-921-AC-23")]
fn component_assignment_impl<E>(
    edges: &[Vec<usize>],
    reverse: &[Vec<usize>],
    selected: Option<&[bool]>,
    visit: &mut impl FnMut(ComponentVisit) -> Result<(), E>,
    entered: &mut impl FnMut(usize) -> Result<(), E>,
    malformed: impl Fn() -> E,
) -> Result<(Vec<usize>, Vec<Vec<usize>>), E> {
    let count = edges.len();
    if selected.is_some_and(|mask| mask.len() != count) {
        return Err(malformed());
    }
    let included = |node: usize| selected.is_none_or(|mask| mask[node]);
    let mut seen = vec![false; count];
    let mut order = Vec::new();
    for start in 0..count {
        if included(start) {
            visit(ComponentVisit::OrderRoot)?;
        }
        if !included(start) || seen[start] {
            continue;
        }
        visit(ComponentVisit::OrderNode)?;
        entered(start)?;
        seen[start] = true;
        let mut stack = vec![(start, 0)];
        while let Some((state, offset)) = stack.last_mut() {
            visit(ComponentVisit::OrderStep)?;
            if let Some(&next) = edges[*state].get(*offset) {
                *offset += 1;
                if next >= count {
                    return Err(malformed());
                }
                if included(next) && !seen[next] {
                    visit(ComponentVisit::OrderNode)?;
                    entered(next)?;
                    seen[next] = true;
                    stack.push((next, 0));
                }
            } else {
                let (state, _) = stack.pop().ok_or_else(&malformed)?;
                order.push(state);
            }
        }
    }
    let mut component_of = vec![usize::MAX; count];
    let mut components = Vec::new();
    for start in order.into_iter().rev() {
        visit(ComponentVisit::AssignmentRoot)?;
        if component_of[start] != usize::MAX {
            continue;
        }
        let index = components.len();
        let mut component = Vec::new();
        let mut stack = vec![start];
        component_of[start] = index;
        while let Some(state) = stack.pop() {
            visit(ComponentVisit::AssignmentNode)?;
            component.push(state);
            for &next in reverse.get(state).ok_or_else(&malformed)? {
                visit(ComponentVisit::AssignmentEdge)?;
                if next >= count {
                    return Err(malformed());
                }
                if included(next) && component_of[next] == usize::MAX {
                    component_of[next] = index;
                    stack.push(next);
                }
            }
        }
        components.push(component);
    }
    Ok((component_of, components))
}

/// Iterative Tarjan decomposition over a graph whose node indexes are bounded
/// by `count`.
pub(crate) fn tarjan_components<E>(
    roots: &[usize],
    edges: &[Vec<usize>],
    count: usize,
    visit: &mut impl FnMut(ComponentVisit) -> Result<(), E>,
    malformed: impl Fn() -> E,
) -> Result<Vec<Vec<usize>>, E> {
    let mut number = vec![usize::MAX; count];
    let mut low = vec![0_usize; count];
    let mut on_stack = vec![false; count];
    let mut stack = Vec::new();
    let mut next_number = 0_usize;
    let mut components = Vec::new();
    for &root in roots {
        if root >= count {
            return Err(malformed());
        }
        if number[root] != usize::MAX {
            continue;
        }
        number[root] = next_number;
        low[root] = next_number;
        next_number += 1;
        stack.push(root);
        on_stack[root] = true;
        let mut calls = vec![(root, 0)];
        while let Some(&(node, edge)) = calls.last() {
            visit(ComponentVisit::TarjanStep)?;
            let successors = edges.get(node).ok_or_else(&malformed)?;
            if let Some(&successor) = successors.get(edge) {
                if successor >= count {
                    return Err(malformed());
                }
                if let Some(top) = calls.last_mut() {
                    top.1 += 1;
                }
                if number[successor] == usize::MAX {
                    number[successor] = next_number;
                    low[successor] = next_number;
                    next_number += 1;
                    stack.push(successor);
                    on_stack[successor] = true;
                    calls.push((successor, 0));
                } else if on_stack[successor] {
                    low[node] = low[node].min(number[successor]);
                }
            } else {
                calls.pop();
                if let Some(&(parent, _)) = calls.last() {
                    low[parent] = low[parent].min(low[node]);
                }
                if low[node] == number[node] {
                    let mut component = Vec::new();
                    loop {
                        let member = stack.pop().ok_or_else(&malformed)?;
                        on_stack[member] = false;
                        component.push(member);
                        if member == node {
                            break;
                        }
                    }
                    component.sort_unstable();
                    components.push(component);
                }
            }
        }
    }
    Ok(components)
}

#[implements("FR-921-AC-23")]
fn component_assignment_entered<E>(
    edges: &[Vec<usize>],
    reverse: &[Vec<usize>],
    selected: Option<&[bool]>,
    tick: &mut impl FnMut(ComponentPass) -> Result<(), E>,
    entered: &mut impl FnMut(usize) -> Result<(), E>,
    malformed: impl Fn() -> E,
) -> Result<(Vec<usize>, Vec<Vec<usize>>), E> {
    let mut observe = |event| match event {
        ComponentVisit::OrderStep => tick(ComponentPass::Order),
        ComponentVisit::AssignmentNode | ComponentVisit::AssignmentEdge => {
            tick(ComponentPass::Assign)
        }
        ComponentVisit::OrderRoot
        | ComponentVisit::OrderNode
        | ComponentVisit::AssignmentRoot
        | ComponentVisit::TarjanStep => Ok(()),
    };
    component_assignment_impl(edges, reverse, selected, &mut observe, entered, malformed)
}

/// Components in ascending least-node order, with ascending members, matching
/// the node discovery order used by timed certificate witnesses.
#[implements("FR-245-AC-5", "FR-249-AC-1")]
pub(crate) fn ordered_components<E>(
    edges: &[Vec<usize>],
    reverse: &[Vec<usize>],
    selected: Option<&[bool]>,
    tick: &mut impl FnMut(ComponentPass) -> Result<(), E>,
    malformed: impl Fn() -> E,
) -> Result<Vec<Vec<usize>>, E> {
    ordered_components_entered(edges, reverse, selected, tick, &mut |_| Ok(()), malformed)
}

#[implements("FR-245-AC-5", "FR-249-AC-1")]
fn ordered_components_entered<E>(
    edges: &[Vec<usize>],
    reverse: &[Vec<usize>],
    selected: Option<&[bool]>,
    tick: &mut impl FnMut(ComponentPass) -> Result<(), E>,
    entered: &mut impl FnMut(usize) -> Result<(), E>,
    malformed: impl Fn() -> E,
) -> Result<Vec<Vec<usize>>, E> {
    tick(ComponentPass::Order)?;
    let (assignment, groups) =
        component_assignment_entered(edges, reverse, selected, tick, entered, &malformed)?;
    let count = groups.len();
    drop(groups);
    let mut canonical = vec![usize::MAX; count];
    let mut result: Vec<Vec<usize>> = Vec::with_capacity(count);
    for (node, &group) in assignment.iter().enumerate() {
        if group == usize::MAX {
            continue;
        }
        tick(ComponentPass::Assign)?;
        if canonical[group] == usize::MAX {
            canonical[group] = result.len();
            result.push(Vec::new());
        }
        result[canonical[group]].push(node);
    }
    Ok(result)
}

/// Why a [`ProductGraph`] refused a construction step: the checker's own
/// product, not the certificate, is at fault.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub(crate) enum ProductGraphError {
    /// The product state was added before.
    #[error("the product state was added twice")]
    DuplicateState,
    /// An edge or an acceptance set names a state that was not added.
    #[error("the product graph names a state it does not hold")]
    UnknownState,
    /// A fairness-graph refusal.
    #[error(transparent)]
    Fairness(#[from] FairnessError),
}

/// The product graph the checker recomputed for a TP-4 item: its reached
/// product states, in the order the checker reached them, the edges it
/// computed between them, each state's enabled set and the acceptance sets.
#[derive(Clone, Debug, Default)]
pub(crate) struct ProductGraph<K = ProductStateRef> {
    edges: Vec<Vec<Edge>>,
    enabled: Vec<BTreeSet<Identity>>,
    acceptance: Vec<BTreeSet<Vertex>>,
    states: Vec<K>,
    vertices: BTreeMap<K, Vertex>,
}

impl<K: Clone + Ord> ProductGraph<K> {
    /// An empty product graph.
    pub(crate) fn new() -> Self {
        Self {
            edges: Vec::new(),
            enabled: Vec::new(),
            acceptance: Vec::new(),
            states: Vec::new(),
            vertices: BTreeMap::new(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.states.len()
    }

    /// Add the reached product state `state`, at which exactly the
    /// transition identities in `enabled` are enabled (ADR-019 FS-1: its
    /// model state's enabled set).
    pub(crate) fn add_state(
        &mut self,
        state: K,
        enabled: impl IntoIterator<Item = Identity>,
    ) -> Result<Vertex, ProductGraphError> {
        if self.vertices.contains_key(&state) {
            return Err(ProductGraphError::DuplicateState);
        }
        let vertex = Vertex::new(self.states.len());
        self.edges.push(Vec::new());
        self.enabled.push(enabled.into_iter().collect());
        self.vertices.insert(state.clone(), vertex);
        self.states.push(state);
        Ok(vertex)
    }

    /// Add an edge the checker computed, after the edges already out of
    /// `from`.
    pub(crate) fn add_edge(
        &mut self,
        from: Vertex,
        to: Vertex,
        label: EdgeLabel,
    ) -> Result<(), ProductGraphError> {
        self.require_vertex(to)?;
        self.require_vertex(from)?;
        if let Some(out) = self.edges.get_mut(from.index()) {
            out.push(Edge { target: to, label });
        }
        Ok(())
    }

    /// Add the next acceptance set of the negated formula's automaton, in
    /// FR-338's canonical set order.
    pub(crate) fn add_acceptance_set(
        &mut self,
        members: impl IntoIterator<Item = Vertex>,
    ) -> Result<(), ProductGraphError> {
        let members = members.into_iter().collect::<BTreeSet<_>>();
        for vertex in &members {
            self.require_vertex(*vertex)?;
        }
        self.acceptance.push(members);
        Ok(())
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.states.is_empty()
    }

    fn state(&self, vertex: Vertex) -> Option<&K> {
        self.states.get(vertex.index())
    }

    fn require_vertex(&self, vertex: Vertex) -> Result<(), ProductGraphError> {
        if vertex.index() < self.states.len() {
            Ok(())
        } else {
            Err(FairnessError::UnknownVertex { vertex }.into())
        }
    }

    pub(crate) fn edges_from(&self, vertex: Vertex) -> &[Edge] {
        self.edges.get(vertex.index()).map_or(&[], Vec::as_slice)
    }
}

/// Whether the selected subgraph contains a fair accepting cycle. Every
/// refinement is completed even after a fair component is found, so a later
/// cancellation still denies the query rather than admitting partial evidence.
#[implements(
    "FR-130-AC-1",
    "FR-130-AC-2",
    "FR-130-AC-3",
    "FR-130-AC-5",
    "FR-130-AC-6",
    "FR-228-AC-3"
)]
pub(crate) fn has_fair_cycle<K: Clone + Ord>(
    graph: &ProductGraph<K>,
    within: &BTreeSet<Vertex>,
    constraints: &[Constraint],
    exec: &EvalContext<'_>,
) -> Result<bool, FairnessError> {
    Ok(!fair_component_vertices(graph, within, constraints, exec)?.is_empty())
}

/// The vertices of every fair component of the selected subgraph, the fair
/// components of every refinement included, found by the same traversal as
/// [`has_fair_cycle`].
#[implements(
    "FR-130-AC-1",
    "FR-130-AC-2",
    "FR-130-AC-3",
    "FR-130-AC-5",
    "FR-130-AC-6",
    "FR-228-AC-3"
)]
pub(crate) fn fair_component_vertices<K: Clone + Ord>(
    graph: &ProductGraph<K>,
    within: &BTreeSet<Vertex>,
    constraints: &[Constraint],
    exec: &EvalContext<'_>,
) -> Result<BTreeSet<Vertex>, FairnessError> {
    let poll = || exec.poll().map_err(|_| FairnessError::Cancelled);
    fair_component_vertices_with_work(graph, within, constraints, poll, |_| Ok(()), |error| error)
}

/// The same fair-component traversal with the work count kept by the caller.
pub(super) fn fair_component_vertices_with_work<K: Clone + Ord, E>(
    graph: &ProductGraph<K>,
    within: &BTreeSet<Vertex>,
    constraints: &[Constraint],
    poll: impl Fn() -> Result<(), E>,
    work: impl Fn(u64) -> Result<(), E>,
    malformed: impl Fn(FairnessError) -> E,
) -> Result<BTreeSet<Vertex>, E> {
    struct Level {
        components: std::vec::IntoIter<Vec<usize>>,
        removed: BTreeSet<Identity>,
    }

    let decompose = |within: &BTreeSet<Vertex>, removed: BTreeSet<Identity>| {
        // Match the original fairness phase: one poll per decomposition and
        // one before each first DFS entry, without adding an edge-work tariff.
        poll()?;
        let count = graph.states.len();
        for vertex in within {
            work(1)?;
            if vertex.index() >= count {
                return Err(malformed(FairnessError::UnknownVertex { vertex: *vertex }));
            }
        }
        if within.is_empty() {
            return Ok(Level {
                components: Vec::new().into_iter(),
                removed,
            });
        }
        let mut selected = vec![false; count];
        for vertex in within {
            selected[vertex.index()] = true;
        }
        let mut edges = vec![Vec::new(); count];
        let mut reverse = vec![Vec::new(); count];
        for vertex in within {
            let source = vertex.index();
            for edge in graph.edges_from(*vertex) {
                work(1)?;
                let target = edge.target.index();
                if target >= count {
                    return Err(malformed(FairnessError::UnknownVertex {
                        vertex: edge.target,
                    }));
                }
                if selected[target] && edge_is_live(edge, &removed) {
                    edges[source].push(target);
                    reverse[target].push(source);
                }
            }
        }
        let components = ordered_components_entered(
            &edges,
            &reverse,
            Some(&selected),
            &mut |_| work(1),
            &mut |_| poll(),
            || {
                malformed(FairnessError::UnknownVertex {
                    vertex: Vertex::new(count),
                })
            },
        )?;
        Ok(Level {
            components: components.into_iter(),
            removed,
        })
    };

    let mut levels = vec![decompose(within, BTreeSet::new())?];
    let mut fair = BTreeSet::new();
    while let Some(level) = levels.last_mut() {
        let Some(component) = level.components.next() else {
            levels.pop();
            continue;
        };
        let members: BTreeSet<_> = component.iter().copied().map(Vertex::new).collect();
        let removed = &level.removed;
        let inside = |test: &dyn Fn(EdgeLabel) -> bool| {
            members.iter().any(|vertex| {
                graph.edges_from(*vertex).iter().any(|edge| {
                    members.contains(&edge.target)
                        && edge_is_live(edge, removed)
                        && test(edge.label)
                })
            })
        };
        // Each pass over the component's outgoing edges is bounded by this
        // adjacency size. Test passes can short-circuit.
        let adjacency = members.iter().fold(0_u64, |total, &vertex| {
            total.saturating_add(u64::try_from(graph.edges_from(vertex).len()).unwrap_or(u64::MAX))
        });
        let member_count = u64::try_from(members.len()).unwrap_or(u64::MAX);
        let constraint_count = u64::try_from(constraints.len()).unwrap_or(u64::MAX);
        let acceptance_count = u64::try_from(graph.acceptance.len()).unwrap_or(u64::MAX);
        work(adjacency.saturating_add(member_count.saturating_mul(acceptance_count)))?;
        if !inside(&|_| true) || graph.acceptance.iter().any(|set| set.is_disjoint(&members)) {
            continue;
        }
        let enabled = |vertex: Vertex, constraint: &Constraint| {
            graph
                .enabled
                .get(vertex.index())
                .and_then(|enabled| is_enabled_in(constraint, enabled))
                .unwrap_or(false)
        };
        let taken = |constraint: &Constraint| inside(&|label| is_taken_by(constraint, label));
        work(
            (adjacency.saturating_mul(2).saturating_add(member_count))
                .saturating_mul(constraint_count),
        )?;
        if constraints.iter().any(|constraint| {
            constraint.obligation == Obligation::Enablement(Strength::Weak)
                && members.iter().all(|vertex| enabled(*vertex, constraint))
                && !taken(constraint)
        }) {
            continue;
        }
        let strong: Vec<_> = constraints
            .iter()
            .filter(|constraint| {
                constraint.obligation == Obligation::Enablement(Strength::Strong)
                    && members.iter().any(|vertex| enabled(*vertex, constraint))
                    && !taken(constraint)
            })
            .collect();
        let visibility: Vec<_> = constraints
            .iter()
            .filter(|constraint| {
                matches!(constraint.obligation, Obligation::Visibility { .. })
                    && inside(&|label| is_owed_by(constraint, label))
                    && !taken(constraint)
            })
            .collect();
        if strong.is_empty() && visibility.is_empty() {
            fair.extend(members.iter().copied());
            continue;
        }
        let mut cut = removed.clone();
        for constraint in visibility {
            if let Obligation::Visibility { loads } = &constraint.obligation {
                cut.extend(loads.iter().copied());
            }
        }
        let remaining = members
            .into_iter()
            .filter(|vertex| !strong.iter().any(|constraint| enabled(*vertex, constraint)))
            .collect();
        levels.push(decompose(&remaining, cut)?);
    }
    Ok(fair)
}

/// A finished check: the rejection or stop to return.
type Step<T> = Result<T, TemporalCertificateCheck>;

/// The component index owning each state of a level's scope, and each
/// component's vertices in listed order.
type Partition = (BTreeMap<Vertex, usize>, Vec<Vec<Vertex>>);

/// One level of components to check: the states they must partition, the
/// edge identities enclosing visibility refinements removed, the
/// components, and the locus of an empty component.
struct Level<'c, K> {
    scope: BTreeSet<Vertex>,
    removed: BTreeSet<Identity>,
    components: &'c [Component<K>],
    fallback: K,
}

/// The certificate key's rejection locus, independent of the graph's domain.
pub(crate) trait CertificateState: Clone + Ord {
    fn locus(self) -> CertificateLocus;
}

impl CertificateState for ProductStateRef {
    fn locus(self) -> CertificateLocus {
        CertificateLocus::ProductState(self)
    }
}

/// The product graph holds no state, so [`check_partition`] has none to name
/// in a rejection. A caller whose product can be empty decides that case
/// before it calls.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the product graph holds no state")]
pub(crate) struct EmptyProduct;

/// FR-339's partition, edge and witness checks of `components` over
/// `product` under the clause's resolved `constraints`, polling the execution
/// context at every component, listed state and computed edge. It counts no
/// stage limit (see the module doc).
#[implements(
    "FR-339-AC-1",
    "FR-339-AC-2",
    "FR-339-AC-3",
    "FR-339-AC-6",
    "FR-339-AC-7"
)]
pub(crate) fn check_partition<K: CertificateState>(
    product: &ProductGraph<K>,
    components: &[Component<K>],
    constraints: &[Constraint],
    exec: &EvalContext<'_>,
) -> Result<TemporalCertificateCheck, EmptyProduct> {
    let least = product.states.iter().min().cloned().ok_or(EmptyProduct)?;
    let checker = Checker {
        product,
        constraints,
        exec,
    };
    let mut stack = vec![Level {
        scope: (0..product.states.len()).map(Vertex::new).collect(),
        removed: BTreeSet::new(),
        components,
        fallback: least,
    }];
    while let Some(level) = stack.pop() {
        match checker.level(&level) {
            Ok(mut sub) => {
                sub.reverse();
                stack.extend(sub);
            }
            Err(halt) => return Ok(halt),
        }
    }
    Ok(TemporalCertificateCheck::Accepted)
}

struct Checker<'p, K> {
    product: &'p ProductGraph<K>,
    constraints: &'p [Constraint],
    exec: &'p EvalContext<'p>,
}

impl<'p, K: CertificateState> Checker<'p, K> {
    fn poll(&self) -> Step<()> {
        self.exec
            .poll()
            .map_err(|record| TemporalCertificateCheck::Stopped(crate::certificate::exact_ops::stopped_cause(record)))
    }

    /// Check one level; the `sub` levels of its refining witnesses, in
    /// listed order.
    fn level<'c>(&self, level: &Level<'c, K>) -> Step<Vec<Level<'c, K>>> {
        let (owner, members) = self.partition(level)?;
        self.edges(level, &members, &owner)?;
        let mut sub = Vec::new();
        for (component, members) in level.components.iter().zip(&members) {
            self.poll()?;
            if let Some(refinement) = self.witness(component, members, level)? {
                sub.push(refinement);
            }
        }
        Ok(sub)
    }

    /// The component that owns each state of the scope, and each
    /// component's vertices, in listed order; `NotPartition` when the
    /// components do not partition the scope.
    fn partition(&self, level: &Level<'_, K>) -> Step<Partition> {
        let mut owner = BTreeMap::new();
        let mut members = Vec::with_capacity(level.components.len());
        for (index, component) in level.components.iter().enumerate() {
            self.poll()?;
            if component.states.is_empty() {
                return Err(reject(
                    CertificateRule::NotPartition,
                    level.fallback.clone(),
                ));
            }
            let mut vertices = Vec::with_capacity(component.states.len());
            for state in &component.states {
                self.poll()?;
                let vertex = self
                    .product
                    .vertices
                    .get(state)
                    .copied()
                    .filter(|vertex| level.scope.contains(vertex))
                    .ok_or_else(|| reject(CertificateRule::NotPartition, state.clone()))?;
                if owner.insert(vertex, index).is_some() {
                    return Err(reject(CertificateRule::NotPartition, state.clone()));
                }
                vertices.push(vertex);
            }
            members.push(vertices);
        }
        let uncovered = level
            .scope
            .iter()
            .filter(|vertex| !owner.contains_key(vertex))
            .filter_map(|vertex| self.product.state(*vertex))
            .min();
        if let Some(state) = uncovered {
            return Err(reject(CertificateRule::NotPartition, state.clone()));
        }
        Ok((owner, members))
    }

    /// `BackwardEdge` at the source of the first computed edge, between two
    /// states of the scope, that goes to an earlier component.
    #[implements("FR-339-AC-2", "FR-339-AC-3")]
    fn edges(
        &self,
        level: &Level<'_, K>,
        members: &[Vec<Vertex>],
        owner: &BTreeMap<Vertex, usize>,
    ) -> Step<()> {
        for (index, (component, vertices)) in level.components.iter().zip(members).enumerate() {
            for (state, vertex) in component.states.iter().zip(vertices) {
                for edge in self.product.edges_from(*vertex) {
                    self.poll()?;
                    if edge_is_live(edge, &level.removed)
                        && owner
                            .get(&edge.target)
                            .is_some_and(|target| *target < index)
                    {
                        return Err(reject(CertificateRule::BackwardEdge, state.clone()));
                    }
                }
            }
        }
        Ok(())
    }

    /// Check `component`'s witness over its vertices `members`, which the
    /// partition check found nonempty, in `level`'s subgraph: the level its
    /// `UnfairVisibility` or `UnfairStrong` refinement must pass, if it has
    /// one.
    #[implements("FR-339-AC-1", "FR-339-AC-2", "FR-339-AC-3", "FR-339-AC-7")]
    fn witness<'c>(
        &self,
        component: &'c Component<K>,
        members: &[Vertex],
        level: &Level<'_, K>,
    ) -> Step<Option<Level<'c, K>>> {
        // The partition check rejected an empty component before this.
        let first = component.states.first().unwrap_or(&level.fallback).clone();
        let fails = || reject(CertificateRule::WitnessFails, first.clone());
        let inside: BTreeSet<Vertex> = members.iter().copied().collect();
        let removed = &level.removed;
        let holds = match &component.witness {
            ComponentWitness::Trivial => {
                inside.len() == 1 && !self.taken_inside(&inside, removed, |_| true)?
            }
            ComponentWitness::MissingAcceptance { set } => index(*set)
                .and_then(|set| self.product.acceptance.get(set))
                .is_some_and(|accepting| accepting.is_disjoint(&inside)),
            ComponentWitness::UnfairWeak { constraint } => match self.constraint(*constraint) {
                Some(constraint)
                    if constraint.obligation == Obligation::Enablement(Strength::Weak) =>
                {
                    self.enabled_everywhere(&inside, constraint)?
                        && !self.taken_inside(&inside, removed, |label| {
                            is_taken_by(constraint, label)
                        })?
                }
                Some(_) | None => false,
            },
            ComponentWitness::UnfairVisibility { constraints, sub } => {
                let mut cut = removed.clone();
                for constraint in constraints {
                    let Some(constraint) = self.constraint(*constraint) else {
                        return Err(fails());
                    };
                    let Obligation::Visibility { loads } = &constraint.obligation else {
                        return Err(fails());
                    };
                    let owed =
                        self.taken_inside(&inside, removed, |label| is_owed_by(constraint, label))?;
                    let taken = self
                        .taken_inside(&inside, removed, |label| is_taken_by(constraint, label))?;
                    if !owed || taken {
                        return Err(fails());
                    }
                    cut.extend(loads.iter().copied());
                }
                return Ok(Some(Level {
                    scope: inside,
                    removed: cut,
                    components: sub,
                    fallback: first,
                }));
            }
            ComponentWitness::UnfairStrong { constraints, sub } => {
                let mut failing = Vec::with_capacity(constraints.len());
                for constraint in constraints {
                    match self.constraint(*constraint) {
                        Some(constraint)
                            if constraint.obligation
                                == Obligation::Enablement(Strength::Strong) =>
                        {
                            failing.push(constraint);
                        }
                        Some(_) | None => return Err(fails()),
                    }
                }
                for constraint in &failing {
                    if self
                        .taken_inside(&inside, removed, |label| is_taken_by(constraint, label))?
                    {
                        return Err(fails());
                    }
                }
                let mut scope = BTreeSet::new();
                for vertex in &inside {
                    self.poll()?;
                    let enabled = self.product.enabled.get(vertex.index());
                    let quiet = !failing.iter().any(|constraint| {
                        enabled.and_then(|enabled| is_enabled_in(constraint, enabled)) == Some(true)
                    });
                    if quiet {
                        scope.insert(*vertex);
                    }
                }
                return Ok(Some(Level {
                    scope,
                    removed: removed.clone(),
                    components: sub,
                    fallback: first,
                }));
            }
        };
        if holds {
            Ok(None)
        } else {
            Err(fails())
        }
    }

    fn constraint(&self, at: u32) -> Option<&'p Constraint> {
        index(at).and_then(|at| self.constraints.get(at))
    }

    #[implements("FR-339-AC-1", "FR-339-AC-2", "FR-339-AC-7")]
    fn enabled_everywhere(&self, inside: &BTreeSet<Vertex>, constraint: &Constraint) -> Step<bool> {
        for vertex in inside {
            self.poll()?;
            let enabled = self.product.enabled.get(vertex.index());
            if enabled.and_then(|enabled| is_enabled_in(constraint, enabled)) != Some(true) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether an edge of the level's subgraph (taking no identity in
    /// `removed`) with both ends in `inside` has a label `takes` admits.
    #[implements("FR-339-AC-2", "FR-339-AC-3", "FR-339-AC-7")]
    fn taken_inside(
        &self,
        inside: &BTreeSet<Vertex>,
        removed: &BTreeSet<Identity>,
        takes: impl Fn(EdgeLabel) -> bool,
    ) -> Step<bool> {
        for vertex in inside {
            for edge in self.product.edges_from(*vertex) {
                self.poll()?;
                if inside.contains(&edge.target) && edge_is_live(edge, removed) && takes(edge.label)
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

/// A certificate index as a slice index; `None` when it does not fit, which
/// names no set or constraint.
fn index(at: u32) -> Option<usize> {
    usize::try_from(at).ok()
}

fn reject<K: CertificateState>(rule: CertificateRule, at: K) -> TemporalCertificateCheck {
    TemporalCertificateCheck::Rejected(CertificateRejection {
        rule,
        at: at.locus(),
    })
}

#[cfg(test)]
mod tests {
    use crate::exec_fixture::Root;
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::automaton::AutomatonStateKey;
    use fsl_replay_base::result::terminal_data::IncompleteCause;
    use ix_trace_rs::trace;

    use super::*;

    fn fair_cycle<K: Clone + Ord>(
        graph: &ProductGraph<K>,
        within: &BTreeSet<Vertex>,
        constraints: &[Constraint],
    ) -> Result<bool, FairnessError> {
        let root = Root::new();
        let exec = root.exec();
        has_fair_cycle(graph, within, constraints, &exec)
    }

    fn fair_vertices<K: Clone + Ord>(
        graph: &ProductGraph<K>,
        within: &BTreeSet<Vertex>,
        constraints: &[Constraint],
    ) -> Result<BTreeSet<Vertex>, FairnessError> {
        let root = Root::new();
        let exec = root.exec();
        fair_component_vertices(graph, within, constraints, &exec)
    }

    const UPD_A: Identity = Identity::new(0);
    const UPD_B: Identity = Identity::new(1);

    fn product_state(model: [u8; 2], automaton: &str) -> ProductStateRef {
        let model_state = serde_json::to_vec(&model).expect("the model state encodes");
        ProductStateRef {
            model_state: fsl_eval::simulation::StateKey::from_canonical_bytes(model_state),
            automaton_state: AutomatonStateKey::imported(automaton.as_bytes().to_vec()),
        }
    }

    /// ADR-018 §6's example subject with universe `{a, b}`, both versions
    /// 0, in product with the negation `eventually always not holds(v = 2)`
    /// of FR-126-AC-1's `always eventually holds(c.versionNumber = 2)` for
    /// `c = b`: `q0` carries the eventuality, `q1` its discharged `always`
    /// and is the one acceptance set. Each `attemptUpdate` takes a version
    /// from 0 to 1 to 2 and back to 0, and both are enabled everywhere. Its
    /// 15 product states are every `(va, vb, q0)` and `(va, vb, q1)` with
    /// `vb` not 2.
    struct Example {
        product: ProductGraph,
        /// FR-123's resolved weak `each` constraints: `upd(a)`, `upd(b)`.
        constraints: Vec<Constraint>,
    }

    fn reached(model: [u8; 2], automaton: &str) -> bool {
        automaton == "q0" || model[1] != 2
    }

    fn example() -> Example {
        let mut product = ProductGraph::new();
        let mut vertices = BTreeMap::new();
        for automaton in ["q0", "q1"] {
            for va in 0..3 {
                for vb in 0..3 {
                    if reached([va, vb], automaton) {
                        let vertex = product
                            .add_state(product_state([va, vb], automaton), [UPD_A, UPD_B])
                            .expect("a new state");
                        vertices.insert(([va, vb], automaton), vertex);
                    }
                }
            }
        }
        for (&(model, automaton), &from) in &vertices {
            let moves = [
                (UPD_A, [(model[0] + 1) % 3, model[1]]),
                (UPD_B, [model[0], (model[1] + 1) % 3]),
            ];
            let targets: &[&str] = if automaton == "q0" {
                &["q0", "q1"]
            } else {
                &["q1"]
            };
            for (identity, next) in moves {
                for target in targets {
                    if let Some(to) = vertices.get(&(next, *target)) {
                        product
                            .add_edge(from, *to, EdgeLabel::Transition(identity))
                            .expect("known vertices");
                    }
                }
            }
        }
        let accepting: Vec<Vertex> = vertices
            .iter()
            .filter(|((_, automaton), _)| *automaton == "q1")
            .map(|(_, vertex)| *vertex)
            .collect();
        product
            .add_acceptance_set(accepting)
            .expect("known vertices");
        Example {
            product,
            constraints: vec![Constraint::weak([UPD_A]), Constraint::weak([UPD_B])],
        }
    }

    fn layer(vb: Option<u8>, automaton: &str) -> Vec<ProductStateRef> {
        let mut states = Vec::new();
        for va in 0..3 {
            for b in 0..3 {
                if vb.is_none_or(|vb| vb == b) && reached([va, b], automaton) {
                    states.push(product_state([va, b], automaton));
                }
            }
        }
        states
    }

    /// EN-1's partition of the example: the `q0` layer reaches both
    /// accepting components, `{(*, 0, q1)}` reaches `{(*, 1, q1)}`.
    fn certificate() -> Vec<Component> {
        vec![
            Component {
                states: layer(None, "q0"),
                witness: ComponentWitness::MissingAcceptance { set: 0 },
            },
            Component {
                states: layer(Some(0), "q1"),
                witness: ComponentWitness::UnfairWeak { constraint: 1 },
            },
            Component {
                states: layer(Some(1), "q1"),
                witness: ComponentWitness::UnfairWeak { constraint: 1 },
            },
        ]
    }

    fn check(
        product: &ProductGraph,
        components: &[Component],
        constraints: &[Constraint],
    ) -> TemporalCertificateCheck {
        let root = Root::new();
        let exec = root.exec();
        check_partition(product, components, constraints, &exec)
            .expect("the product holds states")
    }

    fn rejected(rule: CertificateRule, at: ProductStateRef) -> TemporalCertificateCheck {
        reject(rule, at)
    }

    fn comparison_owner() -> fsl_foundation::budget::OutputAdmission {
        fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 1_000_000,
                output_bytes: 1_000_000,
            },
        )
    }

    fn assert_check_eq(
        _owner: &mut fsl_foundation::budget::OutputAdmission,
        actual: TemporalCertificateCheck,
        expected: TemporalCertificateCheck,
    ) {
        match (actual, expected) {
            (TemporalCertificateCheck::Accepted, TemporalCertificateCheck::Accepted) => {}
            (
                TemporalCertificateCheck::Rejected(actual),
                TemporalCertificateCheck::Rejected(expected),
            ) => {
                assert_eq!(actual.rule, expected.rule);
                let (
                    CertificateLocus::ProductState(actual),
                    CertificateLocus::ProductState(expected),
                ) = (actual.at, expected.at)
                else {
                    panic!("the SCC checks retain their complete product-state locus")
                };
                for (actual, expected) in [
                    (
                        actual.model_state.as_bytes(),
                        expected.model_state.as_bytes(),
                    ),
                    (
                        actual.automaton_state.as_bytes(),
                        expected.automaton_state.as_bytes(),
                    ),
                ] {
                    assert_eq!(actual.cmp(expected), std::cmp::Ordering::Equal);
                }
            }
            (actual, expected) => {
                panic!("different certificate checks: {actual:?}, expected {expected:?}")
            }
        }
    }

    /// The weak `each` proof's partition: its accepting components carry
    /// `UnfairWeak` naming `upd(b)`, enabled throughout and taken inside
    /// neither, and the check accepts it.
    #[trace("TC-526")]
    #[test]
    fn the_weak_each_partition_is_accepted() {
        let mut comparison = comparison_owner();
        let example = example();
        assert_eq!(example.product.states.len(), 15);
        assert_check_eq(
            &mut comparison,
            check(&example.product, &certificate(), &example.constraints),
            TemporalCertificateCheck::Accepted,
        );
    }

    /// The same product state cannot be added to a product graph twice.
    #[test]
    fn a_product_state_is_added_once() {
        let mut product = example().product;
        assert_eq!(
            product.add_state(product_state([0, 0], "q0"), [UPD_A, UPD_B]),
            Err(ProductGraphError::DuplicateState)
        );
    }

    #[trace("FR-339-AC-2")]
    #[test]
    fn repeated_edges_and_refused_members_keep_the_self_edge_witness_failure() {
        let mut comparison = comparison_owner();
        let p = product_state([0, 0], "q0");
        let q = product_state([1, 0], "q0");
        let mut product = ProductGraph::new();
        let vp = product
            .add_state(p.clone(), [UPD_A, UPD_A])
            .expect("a new state");
        let vq = product.add_state(q.clone(), []).expect("a new state");
        let forward = Edge {
            target: vq,
            label: EdgeLabel::Transition(UPD_A),
        };
        let stutter = Edge {
            target: vp,
            label: EdgeLabel::Stutter,
        };
        for edge in [forward, stutter, forward] {
            product
                .add_edge(vp, edge.target, edge.label)
                .expect("known vertices");
        }
        let unknown = Vertex::new(2);
        assert_eq!(
            product.add_edge(Vertex::new(3), unknown, EdgeLabel::Stutter),
            Err(ProductGraphError::Fairness(FairnessError::UnknownVertex {
                vertex: unknown,
            }))
        );
        assert_eq!(product.edges_from(vp), &[forward, stutter, forward]);
        assert_eq!(product.enabled[vp.index()], BTreeSet::from([UPD_A]));
        product
            .add_acceptance_set([vp, vp])
            .expect("known vertices");
        assert_eq!(
            product.add_acceptance_set([vq, unknown]),
            Err(ProductGraphError::Fairness(FairnessError::UnknownVertex {
                vertex: unknown,
            }))
        );
        assert_eq!(product.acceptance, vec![BTreeSet::from([vp])]);
        assert_check_eq(
            &mut comparison,
            check(
                &product,
                &[
                    Component {
                        states: vec![p.clone()],
                        witness: ComponentWitness::Trivial,
                    },
                    Component {
                        states: vec![q],
                        witness: ComponentWitness::Trivial,
                    },
                ],
                &[],
            ),
            rejected(CertificateRule::WitnessFails, p),
        );
    }

    /// Each tampered partition of the example is rejected at its locus:
    /// `UnfairWeak` naming `upd(a)`, which edges inside `{(*, 0, q1)}`
    /// take; the accepting components listed before the component that
    /// reaches them; one state in two components; and a `Trivial` witness
    /// over a state with a self-edge.
    #[trace("TC-526", "FR-339-AC-2", "FR-282-AC-6")]
    #[test]
    fn a_tampered_partition_is_rejected_at_its_locus() {
        let mut comparison = comparison_owner();
        let example = example();

        let mut taken = certificate();
        taken[1].witness = ComponentWitness::UnfairWeak { constraint: 0 };
        assert_check_eq(
            &mut comparison,
            check(&example.product, &taken, &example.constraints),
            rejected(CertificateRule::WitnessFails, taken[1].states[0].clone()),
        );

        let mut backward = certificate();
        backward.rotate_left(1);
        assert_check_eq(
            &mut comparison,
            check(&example.product, &backward, &example.constraints),
            rejected(CertificateRule::BackwardEdge, product_state([0, 0], "q0")),
        );

        let mut twice = certificate();
        let shared = twice[1].states[0].clone();
        twice[2].states.push(shared.clone());
        assert_check_eq(
            &mut comparison,
            check(&example.product, &twice, &example.constraints),
            rejected(CertificateRule::NotPartition, shared),
        );

        let mut stutter = ProductGraph::new();
        let terminal = product_state([0, 0], "q1");
        let vertex = stutter
            .add_state(terminal.clone(), [])
            .expect("a new state");
        stutter
            .add_edge(vertex, vertex, EdgeLabel::Stutter)
            .expect("a known vertex");
        let trivial = [Component {
            states: vec![terminal.clone()],
            witness: ComponentWitness::Trivial,
        }];
        assert_check_eq(
            &mut comparison,
            check(&stutter, &trivial, &[]),
            rejected(CertificateRule::WitnessFails, terminal),
        );
    }

    /// A partition that leaves a reached state out, or names a state the
    /// checker never reached, is not a partition: the least uncovered state
    /// and the foreign state are the loci.
    #[test]
    fn an_uncovered_or_foreign_state_is_not_a_partition() {
        let mut comparison = comparison_owner();
        let example = example();
        let mut uncovered = certificate();
        let dropped = uncovered[2].states.remove(0);
        assert_check_eq(
            &mut comparison,
            check(&example.product, &uncovered, &example.constraints),
            rejected(CertificateRule::NotPartition, dropped),
        );

        let mut foreign = certificate();
        let unreached = product_state([0, 2], "q1");
        foreign[2].states.push(unreached.clone());
        assert_check_eq(
            &mut comparison,
            check(&example.product, &foreign, &example.constraints),
            rejected(CertificateRule::NotPartition, unreached),
        );
    }

    /// ADR-019 AM-7: a two-state cycle `s -x-> t -y-> s` with a strong
    /// constraint on `z` enabled at `s` alone and never taken. Refining away
    /// `s` leaves `{t}`, which holds no cycle, so `UnfairStrong` holds; a
    /// refinement that keeps `s`, or names a constraint an inside edge
    /// takes, fails.
    #[test]
    fn a_strong_refinement_is_checked_within_its_component() {
        let mut comparison = comparison_owner();
        let (x, y, z) = (Identity::new(0), Identity::new(1), Identity::new(2));
        let (s, t) = (product_state([0, 0], "q1"), product_state([1, 0], "q1"));
        let mut product = ProductGraph::new();
        let sv = product.add_state(s.clone(), [x, z]).expect("a new state");
        let tv = product.add_state(t.clone(), [y]).expect("a new state");
        product
            .add_edge(sv, tv, EdgeLabel::Transition(x))
            .expect("known vertices");
        product
            .add_edge(tv, sv, EdgeLabel::Transition(y))
            .expect("known vertices");
        let strong = |constraint, sub| {
            vec![Component {
                states: vec![s.clone(), t.clone()],
                witness: ComponentWitness::UnfairStrong {
                    constraints: vec![constraint],
                    sub,
                },
            }]
        };
        let only_t = || {
            vec![Component {
                states: vec![t.clone()],
                witness: ComponentWitness::Trivial,
            }]
        };
        let constraints = [Constraint::strong([z]), Constraint::strong([x])];
        assert_check_eq(
            &mut comparison,
            check(&product, &strong(0, only_t()), &constraints),
            TemporalCertificateCheck::Accepted,
        );

        let keeps_s = vec![Component {
            states: vec![s.clone(), t.clone()],
            witness: ComponentWitness::Trivial,
        }];
        assert_check_eq(
            &mut comparison,
            check(&product, &strong(0, keeps_s), &constraints),
            rejected(CertificateRule::NotPartition, s.clone()),
        );
        assert_check_eq(
            &mut comparison,
            check(&product, &strong(1, only_t()), &constraints),
            rejected(CertificateRule::WitnessFails, s.clone()),
        );

        let weak = [Constraint::weak([z])];
        assert_check_eq(
            &mut comparison,
            check(&product, &strong(0, only_t()), &weak),
            rejected(CertificateRule::WitnessFails, s),
        );
    }

    /// A cancelled or expired route stops the check with its own cause; it is
    /// never an acceptance.
    #[test]
    fn a_cancelled_check_stops_with_its_cause() {
        use fsl_foundation::stop_record::StopCause;
        let example = example();
        for (cause, expected) in [
            (CancelCause::Requested, StopCause::Cancelled),
            (CancelCause::Deadline, StopCause::Deadline),
        ] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let root = Root::with_cancel(&cancel);
            let exec = root.exec();
            let checked = check_partition(
                &example.product,
                &certificate(),
                &example.constraints,
                &exec,
            )
            .expect("the product holds states");
            let TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop: record }) = checked
            else {
                panic!("a stopped route settles nothing: {checked:?}");
            };
            assert_eq!(record.cause, expected);
        }
    }

    /// `s -x-> t -y-> s`, where `z` is enabled at `s` alone.
    fn two_cycle(tag: &str) -> (ProductGraph, ProductStateRef, ProductStateRef) {
        let (x, y, z) = (Identity::new(0), Identity::new(1), Identity::new(2));
        let (s, t) = (product_state([0, 0], tag), product_state([1, 0], tag));
        let mut product = ProductGraph::new();
        let sv = product.add_state(s.clone(), [x, z]).expect("a new state");
        let tv = product.add_state(t.clone(), [y]).expect("a new state");
        product
            .add_edge(sv, tv, EdgeLabel::Transition(x))
            .expect("known vertices");
        product
            .add_edge(tv, sv, EdgeLabel::Transition(y))
            .expect("known vertices");
        (product, s, t)
    }

    fn single(states: Vec<ProductStateRef>, witness: ComponentWitness) -> Vec<Component> {
        vec![Component { states, witness }]
    }

    /// A witness that does not prove its rule is refused: `MissingAcceptance`
    /// over a component that holds accepting states or names no set, and
    /// `UnfairWeak` over a constraint that is disabled at one state or names
    /// no constraint.
    #[test]
    fn a_witness_that_proves_nothing_is_refused() {
        let mut comparison = comparison_owner();
        let example = example();
        let mut holds_accepting = certificate();
        holds_accepting[1].witness = ComponentWitness::MissingAcceptance { set: 0 };
        assert_check_eq(
            &mut comparison,
            check(&example.product, &holds_accepting, &example.constraints),
            rejected(
                CertificateRule::WitnessFails,
                holds_accepting[1].states[0].clone(),
            ),
        );

        let mut no_set = certificate();
        no_set[0].witness = ComponentWitness::MissingAcceptance { set: 1 };
        assert_check_eq(
            &mut comparison,
            check(&example.product, &no_set, &example.constraints),
            rejected(CertificateRule::WitnessFails, no_set[0].states[0].clone()),
        );

        let mut no_constraint = certificate();
        no_constraint[1].witness = ComponentWitness::UnfairWeak { constraint: 2 };
        assert_check_eq(
            &mut comparison,
            check(&example.product, &no_constraint, &example.constraints),
            rejected(
                CertificateRule::WitnessFails,
                no_constraint[1].states[0].clone(),
            ),
        );

        let (product, s, t) = two_cycle("q1");
        let disabled_at_t = [Constraint::weak([Identity::new(2)])];
        assert_check_eq(
            &mut comparison,
            check(
                &product,
                &single(
                    vec![s.clone(), t],
                    ComponentWitness::UnfairWeak { constraint: 0 },
                ),
                &disabled_at_t,
            ),
            rejected(CertificateRule::WitnessFails, s),
        );
    }

    /// An empty component is not a partition: at the top level it is
    /// rejected at the least reached state, inside a refinement at the
    /// refined component's first state.
    #[test]
    fn an_empty_component_is_not_a_partition() {
        let mut comparison = comparison_owner();
        let (product, s, t) = two_cycle("q1");
        let empty = single(Vec::new(), ComponentWitness::Trivial);
        assert_check_eq(
            &mut comparison,
            check(&product, &empty, &[]),
            rejected(CertificateRule::NotPartition, s.clone()),
        );

        let constraints = [Constraint::strong([Identity::new(2)])];
        let refined = single(
            vec![t, s.clone()],
            ComponentWitness::UnfairStrong {
                constraints: vec![0],
                sub: empty,
            },
        );
        assert_check_eq(
            &mut comparison,
            check(&product, &refined, &constraints),
            rejected(CertificateRule::NotPartition, refined[0].states[0].clone()),
        );
    }

    /// `s -x-> a -y-> b -w-> s`, `b -v-> a`, with strong `z` enabled at `s`
    /// alone and strong `z2` enabled at `a` alone, neither ever taken. The
    /// quiet states of `{s, a, b}` under `z` are `{a, b}`; under `z2` and
    /// within `{a, b}`, `{b}`.
    fn nested() -> (ProductGraph, [ProductStateRef; 3], [Constraint; 2]) {
        let [x, y, w, v, z, z2] = [0, 1, 2, 3, 4, 5].map(Identity::new);
        let states = [
            product_state([0, 0], "q1"),
            product_state([1, 0], "q1"),
            product_state([2, 0], "q1"),
        ];
        let mut product = ProductGraph::new();
        let s = product.add_state(states[0].clone(), [x, z]).expect("new");
        let a = product.add_state(states[1].clone(), [y, z2]).expect("new");
        let b = product.add_state(states[2].clone(), [v, w]).expect("new");
        for (from, to, label) in [(s, a, x), (a, b, y), (b, s, w), (b, a, v)] {
            product
                .add_edge(from, to, EdgeLabel::Transition(label))
                .expect("known vertices");
        }
        let constraints = [Constraint::strong([z]), Constraint::strong([z2])];
        (product, states, constraints)
    }

    fn nested_certificate(
        [s, a, b]: [ProductStateRef; 3],
        inner: Vec<Component>,
    ) -> Vec<Component> {
        let middle = single(
            vec![a, b.clone()],
            ComponentWitness::UnfairStrong {
                constraints: vec![1],
                sub: inner,
            },
        );
        single(
            vec![s, middle[0].states[0].clone(), b],
            ComponentWitness::UnfairStrong {
                constraints: vec![0],
                sub: middle,
            },
        )
    }

    /// A refinement of a refinement is checked: the innermost level is
    /// accepted when it partitions the quiet states of both, and its empty
    /// component is rejected at the first state of the component it refines.
    #[test]
    fn a_refinement_of_a_refinement_is_checked() {
        let mut comparison = comparison_owner();
        let (product, [s, a, b], constraints) = nested();
        let only_b = single(vec![b.clone()], ComponentWitness::Trivial);
        assert_check_eq(
            &mut comparison,
            check(
                &product,
                &nested_certificate([s.clone(), a.clone(), b.clone()], only_b),
                &constraints,
            ),
            TemporalCertificateCheck::Accepted,
        );

        let empty = single(Vec::new(), ComponentWitness::Trivial);
        assert_check_eq(
            &mut comparison,
            check(
                &product,
                &nested_certificate([s, a.clone(), b], empty),
                &constraints,
            ),
            rejected(CertificateRule::NotPartition, a),
        );
    }

    /// The edge rule applies inside a refinement: the quiet states `a` and
    /// `b` form a cycle, so listing them as two components has an edge back
    /// to the earlier one, at the source of the first such edge.
    #[test]
    fn a_backward_edge_inside_a_refinement_is_rejected() {
        let mut comparison = comparison_owner();
        let (product, [s, a, b], constraints) = nested();
        let split = vec![
            Component {
                states: vec![b.clone()],
                witness: ComponentWitness::Trivial,
            },
            Component {
                states: vec![a.clone()],
                witness: ComponentWitness::Trivial,
            },
        ];
        let certificate = single(
            vec![s, a.clone(), b],
            ComponentWitness::UnfairStrong {
                constraints: vec![0],
                sub: split,
            },
        );
        assert_check_eq(
            &mut comparison,
            check(&product, &certificate, &constraints),
            rejected(CertificateRule::BackwardEdge, a),
        );
    }

    /// The refinements of several `UnfairStrong` components are checked
    /// depth first in listed order: the first failing one is the rejection.
    #[test]
    fn refinements_are_checked_in_listed_order() {
        let mut comparison = comparison_owner();
        let (mut product, s1, t1) = two_cycle("q1");
        let z = Identity::new(2);
        let (s2, t2) = (product_state([0, 1], "q1"), product_state([1, 1], "q1"));
        let sv = product.add_state(s2.clone(), [z]).expect("new");
        let tv = product.add_state(t2.clone(), []).expect("new");
        product
            .add_edge(sv, tv, EdgeLabel::Transition(Identity::new(0)))
            .expect("known vertices");
        product
            .add_edge(tv, sv, EdgeLabel::Transition(Identity::new(1)))
            .expect("known vertices");
        let constraints = [Constraint::strong([z])];
        // Each refinement keeps its non-quiet `s`, a foreign state there.
        let component = |s: &ProductStateRef, t: &ProductStateRef| Component {
            states: vec![s.clone(), t.clone()],
            witness: ComponentWitness::UnfairStrong {
                constraints: vec![0],
                sub: single(vec![s.clone(), t.clone()], ComponentWitness::Trivial),
            },
        };
        let first_then_second = vec![component(&s1, &t1), component(&s2, &t2)];
        assert_check_eq(
            &mut comparison,
            check(&product, &first_then_second, &constraints),
            rejected(CertificateRule::NotPartition, s1),
        );
        let second_then_first = vec![first_then_second[1].clone(), first_then_second[0].clone()];
        assert_check_eq(
            &mut comparison,
            check(&product, &second_then_first, &constraints),
            rejected(CertificateRule::NotPartition, s2),
        );
    }

    /// ADR-025 MF-2 in the certificate check (SR-12217 FND-001): thread
    /// `b`'s loads of `l` are identities 10 (stale) and 11 (mo-last). On the
    /// accepting cycle `a -> b` (stale load), `b -> a`, a visibility
    /// refinement that removes the loads leaves `{b}` then `{a}`, both
    /// trivial, and is accepted; `UnfairWeak` is no witness for a visibility
    /// constraint; a fresh load inside rejects the refinement; and a
    /// load-free self-loop at `a` is a fair cycle the refinement must not
    /// call trivial.
    #[trace("TC-673", "FR-228-AC-3")]
    #[test]
    fn a_visibility_refinement_removes_load_edges_and_keeps_load_free_cycles() {
        let mut comparison = comparison_owner();
        const STALE: Identity = Identity::new(10);
        const FRESH: Identity = Identity::new(11);
        const OTHER: Identity = Identity::new(20);
        let a = || product_state([0, 0], "q1");
        let b = || product_state([0, 1], "q1");
        let graph = |edges: &[(usize, usize, Identity)]| {
            let mut product = ProductGraph::new();
            let enabled = [STALE, FRESH, OTHER];
            let ends = [
                product.add_state(a(), enabled).expect("a new state"),
                product.add_state(b(), enabled).expect("a new state"),
            ];
            for (from, to, label) in edges {
                product
                    .add_edge(ends[*from], ends[*to], EdgeLabel::Transition(*label))
                    .expect("known vertices");
            }
            product.add_acceptance_set(ends).expect("known vertices");
            product
        };
        let refined = |witness| {
            [Component {
                states: vec![a(), b()],
                witness,
            }]
        };
        let visibility = || ComponentWitness::UnfairVisibility {
            constraints: vec![0],
            sub: vec![
                Component {
                    states: vec![b()],
                    witness: ComponentWitness::Trivial,
                },
                Component {
                    states: vec![a()],
                    witness: ComponentWitness::Trivial,
                },
            ],
        };
        let constraints = [Constraint::visibility([STALE, FRESH], [FRESH])];

        let stale = graph(&[(0, 1, STALE), (1, 0, OTHER)]);
        assert_check_eq(
            &mut comparison,
            check(&stale, &refined(visibility()), &constraints),
            TemporalCertificateCheck::Accepted,
        );
        assert_check_eq(
            &mut comparison,
            check(
                &stale,
                &refined(ComponentWitness::UnfairWeak { constraint: 0 }),
                &constraints,
            ),
            rejected(CertificateRule::WitnessFails, a()),
        );
        let fresh = graph(&[(0, 1, STALE), (1, 0, OTHER), (1, 0, FRESH)]);
        assert_check_eq(
            &mut comparison,
            check(&fresh, &refined(visibility()), &constraints),
            rejected(CertificateRule::WitnessFails, a()),
        );
        let self_loop = graph(&[(0, 1, STALE), (1, 0, OTHER), (0, 0, OTHER)]);
        assert_check_eq(
            &mut comparison,
            check(&self_loop, &refined(visibility()), &constraints),
            rejected(CertificateRule::WitnessFails, a()),
        );
    }

    /// FR-339-AC-3 (TC-526 step 3): FR-228-AC-5's SCC on `p`, `q`, `r`
    /// (`p -> q`, `q -> p`, `r -> q`, and the stale load `q -> r`) with `r`
    /// the only accepting state. `{p, q, r}` carries `UnfairVisibility`
    /// naming the pair, with `sub` `{r}` (`Trivial`) then `{p, q}`
    /// (`MissingAcceptance`): accepted although the removed `q -> r` runs
    /// from `{p, q}` to the earlier `{r}`. The witness `UnfairWeak` over the
    /// pair is rejected, and so is the same partition with `q -> r` not
    /// removed, at `BackwardEdge`.
    #[trace("TC-526", "FR-339-AC-3")]
    #[test]
    fn a_removed_edge_is_exempt_from_backward_edge_below_its_witness() {
        let mut comparison = comparison_owner();
        const STALE: Identity = Identity::new(10);
        const FRESH: Identity = Identity::new(11);
        let state = |index: u8| product_state([index, 0], "q1");
        let (p, q, r) = (state(0), state(1), state(2));
        let mut product = ProductGraph::new();
        let ends: Vec<Vertex> = [p.clone(), q.clone(), r.clone()]
            .into_iter()
            .map(|at| product.add_state(at, []).expect("a new state"))
            .collect();
        for (from, to, label) in [
            (0, 1, Identity::new(20)),
            (1, 0, Identity::new(21)),
            (2, 1, Identity::new(22)),
            (1, 2, STALE),
        ] {
            product
                .add_edge(ends[from], ends[to], EdgeLabel::Transition(label))
                .expect("known vertices");
        }
        product
            .add_acceptance_set([ends[2]])
            .expect("known vertices");
        let constraints = [Constraint::visibility([STALE, FRESH], [FRESH])];
        let split = || {
            vec![
                Component {
                    states: vec![r.clone()],
                    witness: ComponentWitness::Trivial,
                },
                Component {
                    states: vec![p.clone(), q.clone()],
                    witness: ComponentWitness::MissingAcceptance { set: 0 },
                },
            ]
        };
        let whole = |witness| {
            vec![Component {
                states: vec![p.clone(), q.clone(), r.clone()],
                witness,
            }]
        };
        assert_check_eq(
            &mut comparison,
            check(
                &product,
                &whole(ComponentWitness::UnfairVisibility {
                    constraints: vec![0],
                    sub: split(),
                }),
                &constraints,
            ),
            TemporalCertificateCheck::Accepted,
        );
        assert_check_eq(
            &mut comparison,
            check(
                &product,
                &whole(ComponentWitness::UnfairWeak { constraint: 0 }),
                &constraints,
            ),
            rejected(CertificateRule::WitnessFails, p.clone()),
        );
        assert_check_eq(
            &mut comparison,
            check(&product, &split(), &constraints),
            rejected(CertificateRule::BackwardEdge, q.clone()),
        );
    }

    /// The certificate EN-1 writes from the filter's witness tree over
    /// `product` (ADR-018 PC-4): each analysis as a component with its
    /// outcome's witness, the components of each level listed in
    /// topological order over the level's kept edges (ties in the filter's
    /// order). A fair outcome has no witness, so it is `None`.
    fn certificate_of(
        product: &ProductGraph,
        analyses: &[fsl_eval::fairness::Analysis],
    ) -> Option<Vec<Component>> {
        use fsl_eval::fairness::{Edge, Outcome};
        let removed = analyses
            .first()
            .map(|analysis| analysis.removed().clone())
            .unwrap_or_default();
        let owner: BTreeMap<Vertex, usize> = analyses
            .iter()
            .enumerate()
            .flat_map(|(at, analysis)| analysis.vertices().iter().map(move |vertex| (*vertex, at)))
            .collect();
        let live = |edge: &Edge| match edge.label {
            EdgeLabel::Transition(identity) => !removed.contains(&identity),
            EdgeLabel::Stutter => true,
        };
        let mut order = Vec::new();
        let mut left: Vec<usize> = (0..analyses.len()).collect();
        while !left.is_empty() {
            let pick = left.iter().copied().find(|&candidate| {
                !left.iter().any(|&other| {
                    other != candidate
                        && analyses[other].vertices().iter().any(|vertex| {
                            product.edges_from(*vertex).iter().any(|edge| {
                                live(edge) && owner.get(&edge.target) == Some(&candidate)
                            })
                        })
                })
            })?;
            left.retain(|&at| at != pick);
            order.push(pick);
        }
        let index = |at: &usize| u32::try_from(*at).expect("a small index");
        order
            .into_iter()
            .map(|at| {
                let analysis = &analyses[at];
                let witness = match analysis.outcome() {
                    Outcome::Trivial => ComponentWitness::Trivial,
                    Outcome::MissingAcceptance { set } => {
                        ComponentWitness::MissingAcceptance { set: index(set) }
                    }
                    Outcome::UnfairWeak { constraint } => ComponentWitness::UnfairWeak {
                        constraint: index(constraint),
                    },
                    Outcome::UnfairVisibility { constraints, sub } => {
                        ComponentWitness::UnfairVisibility {
                            constraints: constraints.iter().map(index).collect(),
                            sub: certificate_of(product, sub)?,
                        }
                    }
                    Outcome::UnfairStrong { constraints, sub } => ComponentWitness::UnfairStrong {
                        constraints: constraints.iter().map(index).collect(),
                        sub: certificate_of(product, sub)?,
                    },
                    Outcome::Fair => return None,
                };
                Some(Component {
                    states: analysis
                        .vertices()
                        .iter()
                        .map(|vertex| product.state(*vertex).cloned())
                        .collect::<Option<_>>()?,
                    witness,
                })
            })
            .collect()
    }

    /// SR-12217 FND-004: states 0 to 2, a strong constraint enabled only at
    /// 0 and never taken, the fresh load `0 -> 1`, `1 -> 0`, the stale load
    /// `1 -> 2` and `2 -> 1`, states 1 and 2 accepting. The pair does not
    /// fail on the whole SCC (its fresh load is inside), so the one step
    /// removes only state 0; the pair then fails on `{1, 2}` below. The
    /// certificate the filter's witness tree gives is accepted.
    #[trace("TC-673", "FR-228-AC-8")]
    #[test]
    fn a_pair_failing_only_after_a_strong_removal_certifies_once() {
        let mut comparison = comparison_owner();
        use fsl_eval::fairness::Graph;

        const STRONG: Identity = Identity::new(9);
        const STALE: Identity = Identity::new(10);
        const FRESH: Identity = Identity::new(11);
        let mut product = ProductGraph::new();
        let mut native = Graph::new();
        let mut native_ends = Vec::new();
        let ends: Vec<Vertex> = (0..3_u8)
            .map(|index| {
                let enabled = if index == 0 { vec![STRONG] } else { vec![] };
                native_ends.push(native.add_vertex(enabled.iter().copied()));
                product
                    .add_state(product_state([index, 0], "q1"), enabled)
                    .expect("a new state")
            })
            .collect();
        for (from, to, label) in [
            (0, 1, FRESH),
            (1, 0, Identity::new(20)),
            (1, 2, STALE),
            (2, 1, Identity::new(21)),
        ] {
            native
                .add_edge(
                    native_ends[from],
                    native_ends[to],
                    EdgeLabel::Transition(label),
                )
                .expect("known native vertices");
            product
                .add_edge(ends[from], ends[to], EdgeLabel::Transition(label))
                .expect("known vertices");
        }
        product
            .add_acceptance_set([ends[1], ends[2]])
            .expect("known vertices");
        native
            .add_acceptance_set([native_ends[1], native_ends[2]])
            .expect("known native vertices");
        let constraints = [
            Constraint::strong([STRONG]),
            Constraint::visibility([STALE, FRESH], [FRESH]),
        ];
        let all: BTreeSet<Vertex> = native.vertices().collect();
        let analyses = fsl_eval::fairness::analyze(&native, &all, &constraints, &Cancel::new())
            .expect("the filter runs");
        assert!(fsl_eval::fairness::Analysis::first_fair_in(&analyses).is_none());
        let certificate = certificate_of(&product, &analyses).expect("no fair component");
        assert_check_eq(
            &mut comparison,
            check(&product, &certificate, &constraints),
            TemporalCertificateCheck::Accepted,
        );
    }

    fn literal_cycle_graph(
        enabled: &[&[Identity]],
        edges: &[(usize, usize, EdgeLabel)],
        acceptance: &[&[usize]],
    ) -> ProductGraph<usize> {
        let mut graph = ProductGraph::new();
        for (node, identities) in enabled.iter().enumerate() {
            graph.add_state(node, identities.iter().copied()).unwrap();
        }
        for &(from, to, label) in edges {
            graph
                .add_edge(Vertex::new(from), Vertex::new(to), label)
                .unwrap();
        }
        for members in acceptance {
            graph
                .add_acceptance_set(members.iter().copied().map(Vertex::new))
                .unwrap();
        }
        graph
    }

    /// Hand-derived: states 0 and 1 form a cycle, but the strong constraint
    /// on `UPD_A` is enabled at 0 and never taken inside it, so refining the
    /// component without 0 leaves state 1 alone with no step: no fair state.
    /// State 2 loops on itself, enables nothing and is the only fair state.
    #[test]
    #[trace("FR-130-AC-5")]
    fn fair_component_vertices_collects_only_the_fair_components() {
        let edge = EdgeLabel::Stutter;
        let graph = literal_cycle_graph(
            &[&[UPD_A], &[], &[]],
            &[(0, 1, edge), (1, 0, edge), (2, 2, edge)],
            &[],
        );
        let selected: BTreeSet<Vertex> = (0..3).map(Vertex::new).collect();
        let strong = crate::certificate::fairness::enablement_constraint(
            filament_semantic_value::fairness::FairnessKind::Strong,
            [UPD_A],
        );
        assert_eq!(
            fair_vertices(&graph, &selected, std::slice::from_ref(&strong)),
            Ok([Vertex::new(2)].into_iter().collect())
        );
        assert_eq!(
            fair_cycle(&graph, &selected, &[strong]),
            Ok(true)
        );
        assert_eq!(
            fair_vertices(&graph, &selected, &[]),
            Ok(selected.clone())
        );
    }

    #[test]
    #[trace("FR-130-AC-1", "FR-130-AC-2", "FR-130-AC-5")]
    fn own_fair_cycle_refines_every_untaken_strong_constraint() {
        let edge = EdgeLabel::Stutter;
        let cycle = [(0, 1, edge), (1, 0, edge)];
        let selected = [Vertex::new(0), Vertex::new(1)].into_iter().collect();
        let weak = crate::certificate::fairness::enablement_constraint(
            filament_semantic_value::fairness::FairnessKind::Weak,
            [UPD_A],
        );
        let strong = crate::certificate::fairness::enablement_constraint(
            filament_semantic_value::fairness::FairnessKind::Strong,
            [UPD_A],
        );
        let graph = literal_cycle_graph(&[&[UPD_A], &[]], &cycle, &[]);
        assert_eq!(
            fair_cycle(&graph, &selected, &[weak]),
            Ok(true)
        );
        assert_eq!(
            fair_cycle(&graph, &selected, std::slice::from_ref(&strong)),
            Ok(false)
        );
        let graph = literal_cycle_graph(
            &[&[UPD_A], &[]],
            &[(0, 1, edge), (1, 0, edge), (1, 1, edge)],
            &[],
        );
        assert_eq!(
            fair_cycle(&graph, &selected, std::slice::from_ref(&strong)),
            Ok(true)
        );
        let second = crate::certificate::fairness::enablement_constraint(
            filament_semantic_value::fairness::FairnessKind::Strong,
            [UPD_B],
        );
        let graph = literal_cycle_graph(&[&[UPD_A], &[UPD_B]], &cycle, &[]);
        assert_eq!(
            fair_cycle(&graph, &selected, &[strong, second]),
            Ok(false)
        );
    }

    #[test]
    #[trace("FR-228-AC-3", "FR-339-AC-7")]
    fn own_fair_cycle_removes_visibility_loads_and_retains_acceptance() {
        let visibility = Constraint {
            members: [UPD_B].into_iter().collect(),
            obligation: Obligation::Visibility {
                loads: [UPD_A].into_iter().collect(),
            },
        };
        let selected = [Vertex::new(0)].into_iter().collect();
        let graph = literal_cycle_graph(&[&[]], &[(0, 0, EdgeLabel::Transition(UPD_A))], &[]);
        assert_eq!(
            fair_cycle(&graph, &selected, std::slice::from_ref(&visibility)),
            Ok(false)
        );
        let graph = literal_cycle_graph(
            &[&[]],
            &[
                (0, 0, EdgeLabel::Transition(UPD_A)),
                (0, 0, EdgeLabel::Stutter),
            ],
            &[],
        );
        assert_eq!(
            fair_cycle(&graph, &selected, &[visibility]),
            Ok(true)
        );
        let selected = [Vertex::new(0), Vertex::new(1)].into_iter().collect();
        let graph = literal_cycle_graph(
            &[&[], &[]],
            &[(0, 0, EdgeLabel::Stutter), (1, 1, EdgeLabel::Stutter)],
            &[&[0], &[1]],
        );
        assert_eq!(
            fair_cycle(&graph, &selected, &[]),
            Ok(false)
        );
        let graph = literal_cycle_graph(
            &[&[], &[]],
            &[(0, 1, EdgeLabel::Stutter), (1, 0, EdgeLabel::Stutter)],
            &[&[0], &[1]],
        );
        assert_eq!(
            fair_cycle(&graph, &selected, &[]),
            Ok(true)
        );
    }

    #[test]
    #[trace("FR-339-AC-1", "FR-339-AC-2")]
    fn own_fair_cycle_requires_an_edge_in_the_selected_scope() {
        let graph = literal_cycle_graph(&[&[], &[]], &[(0, 0, EdgeLabel::Stutter)], &[]);
        assert_eq!(
            fair_cycle(
                &graph,
                &[Vertex::new(0)].into_iter().collect(),
                &[],

            ),
            Ok(true)
        );
        assert_eq!(
            fair_cycle(
                &graph,
                &[Vertex::new(1)].into_iter().collect(),
                &[],

            ),
            Ok(false)
        );
        assert_eq!(
            fair_cycle(&graph, &BTreeSet::new(), &[]),
            Ok(false)
        );
        let foreign = [Vertex::new(2)].into_iter().collect();
        assert_eq!(
            fair_cycle(&graph, &foreign, &[]),
            Err(FairnessError::UnknownVertex {
                vertex: Vertex::new(2)
            })
        );
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let root = Root::with_cancel(&cancel);
            let exec = root.exec();
            assert_eq!(
                has_fair_cycle(&graph, &foreign, &[], &exec),
                Err(FairnessError::Cancelled)
            );
            assert_eq!(cancel.tripped(), Some(cause));
        }
    }

    #[test]
    #[trace("FR-130-AC-3")]
    fn own_fair_cycle_observes_late_original_cancellation_after_a_fair_component() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::{Arc, OnceLock};
        let graph = literal_cycle_graph(
            &[&[], &[UPD_A]],
            &[(0, 0, EdgeLabel::Stutter), (1, 1, EdgeLabel::Stutter)],
            &[],
        );
        let selected = [Vertex::new(0), Vertex::new(1)].into_iter().collect();
        let strong = crate::certificate::fairness::enablement_constraint(
            filament_semantic_value::fairness::FairnessKind::Strong,
            [UPD_A],
        );
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let original = Arc::new(OnceLock::<Cancel>::new());
            let calls = Arc::new(AtomicUsize::new(0));
            let watched = Arc::clone(&original);
            let observed = Arc::clone(&calls);
            let cancel = Cancel::observing(move || {
                if observed.fetch_add(1, Ordering::SeqCst) == 3 {
                    watched.get().unwrap().cancel(cause);
                }
            });
            original
                .set(cancel.clone())
                .expect("one actual caller handle");
            let root = Root::with_cancel(&cancel);
            let exec = root.exec();
            assert_eq!(
                has_fair_cycle(&graph, &selected, std::slice::from_ref(&strong), &exec),
                Err(FairnessError::Cancelled)
            );
            assert_eq!(cancel.tripped(), Some(cause));
            assert_eq!(calls.load(Ordering::SeqCst), 4);
        }
    }

    #[test]
    #[trace("FR-921-AC-23")]
    fn own_component_entry_observer_preserves_the_original_work_sequence() {
        let edges = vec![vec![1, 1, 0], vec![1]];
        let reverse = vec![vec![0], vec![0, 0, 1]];
        let mut work = Vec::new();
        let mut entered = Vec::new();
        let (assignment, components) = component_assignment_entered(
            &edges,
            &reverse,
            None,
            &mut |pass| {
                work.push(pass);
                Ok::<_, ()>(())
            },
            &mut |node| {
                entered.push(node);
                Ok(())
            },
            || (),
        )
        .unwrap();
        assert_eq!(assignment, vec![0, 1]);
        assert_eq!(components, vec![vec![0], vec![1]]);
        assert_eq!(entered, vec![0, 1]);
        assert_eq!(
            work,
            [
                vec![ComponentPass::Order; 6],
                vec![ComponentPass::Assign; 6]
            ]
            .concat()
        );
    }
}
