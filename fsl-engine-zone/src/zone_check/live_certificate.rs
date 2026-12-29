// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-244 over FR-240's liveness product: the certificate of a liveness
//! `Holds` (ADR-026 CF-2).
//!
//! The certificate's nodes and edges are every instance's product, in
//! instance order and each in discovery order: a node carries its instance
//! and entry marks, an edge its step and part or its silent move (a delay
//! into the next cell, or the divergence clock's reset). Its `components`
//! number the strongly connected components the fairness kernels found,
//! topologically (every edge goes to an equal or greater index, ties broken
//! by least node), each with the reason it holds no fair accepting cycle:
//! no cycle, a missing acceptance set, an unfair weak constraint, or unfair
//! strong constraints and the nested numbering of the rest. Its `admitted`
//! part is a path in the first instance's product to a quiescent (dense) or
//! terminal (tick) node, or a cycle through a divergence reset or a tick.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use fsl_eval::fairness::{Analysis, FairnessRefinementStep, Outcome};
use fsl_eval::simulation::model::states_non_zeno;
use fsl_replay_base::certificate::zone_certificate::vocabulary::{
    AcceptanceSet, CertEdge, ComponentReason, Components, DivergenceWitness, DivergentTarget,
    FairnessMember, LuBounds, NonZeno, ProductMark, SilentMove, StoredCertNode,
    UNDEFINED_POSITION_STATE,
};

use super::certificate::{core_zone, integers, Proof};
use crate::numbers::not_positive;
use super::divergence::component_numbers;
use super::liveness::{InstanceProof, Product, Via};
use super::search::{Halt, Run};
use super::ZoneCheckRefusal;

impl Run<'_, '_, '_, '_> {
    /// The certificate of a liveness `Holds` over `proofs`, each
    /// instance's product with no fair accepting cycle.
    pub(super) fn live_certificate(
        &mut self,
        proofs: Vec<InstanceProof>,
        admission: Option<Product>,
    ) -> Result<Proof, Halt> {
        let claim = self
            .claim()
            .ok_or(ZoneCheckRefusal::Fault("liveness-claim"))?;
        let non_zeno = non_zeno(&proofs, states_non_zeno(claim.clause));
        let total: usize = proofs
            .iter()
            .map(|proof| proof.product.vertices.len())
            .sum::<usize>()
            + admission
                .as_ref()
                .map_or(0, |product| product.vertices.len());
        let mut nodes = Vec::with_capacity(total);
        let mut edges = Vec::new();
        let mut initials = Vec::new();
        let mut components = Components {
            numbering: vec![None; total],
            reasons: Vec::new(),
        };
        // Each instance's product edges as certificate edges, by index.
        let mut placed: Vec<Vec<usize>> = Vec::with_capacity(proofs.len() + 1);
        let mut offsets: Vec<usize> = Vec::with_capacity(proofs.len() + 1);
        let mut offset = 0;
        let count = proofs.len();
        let admitted_product = admission.as_ref();
        let products = proofs
            .iter()
            .map(Some)
            .chain(admitted_product.map(|_| None));
        for (instance, proof) in products.enumerate() {
            offsets.push(offset);
            let product = match proof {
                Some(proof) => &proof.product,
                None => admission
                    .as_ref()
                    .ok_or(ZoneCheckRefusal::Fault("admission"))?,
            };
            for (index, vertex) in product.vertices.iter().enumerate() {
                self.poll()?;
                let (_, state_key) = self
                    .timed
                    .system()
                    .state_key(
                        &vertex.state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &self.ctx(),
                    )
                    .map_err(|_| Halt::Refusal(ZoneCheckRefusal::Fault("state-key")))?;
                nodes.push(StoredCertNode {
                    state_key,
                    automaton_state: match vertex.undefined {
                        Some(_) => UNDEFINED_POSITION_STATE,
                        None => vertex.q.index(),
                    },
                    zone: core_zone(&self.num(), &vertex.zone)?,
                    locked: false,
                    product: Some(ProductMark {
                        instance,
                        positioned: vertex.positioned,
                        divergent: vertex.divergent,
                        tail: vertex.tail,
                    }),
                });
                if vertex.initial.is_some() {
                    initials.push(offset + index);
                }
            }
            let mut at = vec![usize::MAX; product.edges.len()];
            for out in &product.out {
                for &index in out {
                    at[index] = edges.len();
                    edges.push(self.cert_edge(product, index, offset)?);
                }
            }
            placed.push(at);
            if let Some(proof) = proof {
                self.number(&proof.analyses, proof, offset, &mut components)?;
            }
            offset += product.vertices.len();
        }
        let first = proofs
            .first()
            .ok_or(ZoneCheckRefusal::Fault("liveness-instance"))?;
        let admitted = match self.admitted_in(&first.product, &placed[0])? {
            Some(witness) => witness,
            None => {
                let product = admission
                    .as_ref()
                    .ok_or(ZoneCheckRefusal::Fault("admitted-witness"))?;
                let at = placed
                    .get(count)
                    .ok_or(ZoneCheckRefusal::Fault("admission"))?;
                let base = offsets.get(count).copied().unwrap_or(0);
                let witness = self
                    .admitted_in(product, at)?
                    .ok_or(ZoneCheckRefusal::Fault("admitted-witness"))?;
                // Its nodes follow the instances', shifted to their place.
                DivergenceWitness {
                    start: witness.start + base,
                    path: witness.path,
                    target: match witness.target {
                        DivergentTarget::Quiescent(node) => DivergentTarget::Quiescent(node + base),
                        DivergentTarget::Terminal(node) => DivergentTarget::Terminal(node + base),
                        DivergentTarget::Cycle(cycle) => DivergentTarget::Cycle(cycle),
                    },
                }
            }
        };
        let num = self.num();
        Ok(Proof {
            scale: num.integer_of_big(&self.scale)?,
            lu_bounds: LuBounds {
                lower: integers(&num, &first.bounds)?,
                upper: integers(&num, &first.bounds)?,
            },
            nodes,
            edges,
            initials,
            components: Some(components),
            non_zeno,
            divergence: None,
            admitted,
            state_graph: None,
        })
    }

    /// Product edge `index` as a certificate edge, its nodes shifted by
    /// `offset`.
    fn cert_edge(
        &mut self,
        product: &Product,
        index: usize,
        offset: usize,
    ) -> Result<CertEdge, Halt> {
        let edge = product.edges[index];
        let (transition, part, silent) = match edge.via {
            Via::Step { step, part } => {
                let steps = self.steps_for(&product.vertices[edge.from].state)?;
                let transition = steps
                    .get(step)
                    .ok_or(ZoneCheckRefusal::Fault("edge-step"))?
                    .transition()
                    .clone();
                (Some(transition), Some(part), None)
            }
            Via::Wait => (None, None, Some(SilentMove::Wait)),
            Via::Diverge => (None, None, Some(SilentMove::Diverge)),
            Via::Stutter => (None, None, None),
        };
        Ok(CertEdge {
            from: offset + edge.from,
            transition,
            task_transition: None,
            part,
            horizon: None,
            to: offset + edge.to,
            silent,
        })
    }

    /// Number `analyses`, components of `proof`'s product, into `into`
    /// topologically, ties broken by least vertex, each with its reason
    /// ([`numbered`], polling for a cancel before each component).
    fn number(
        &self,
        analyses: &[Analysis],
        proof: &InstanceProof,
        offset: usize,
        into: &mut Components,
    ) -> Result<(), Halt> {
        numbered(analyses, proof, offset, into, &|| self.poll())
    }

    /// TD-6's witness in `product`: a path from an initial vertex to a
    /// quiescent (dense) or terminal (tick) vertex, or else to a cycle
    /// through a divergence reset or a tick; `None` when it has neither.
    /// `placed` maps the product's edges to the certificate's. Its vertex
    /// numbers are the product's own.
    pub(super) fn admitted_in(
        &mut self,
        product: &Product,
        placed: &[usize],
    ) -> Result<Option<DivergenceWitness>, Halt> {
        let dense = self.timed.tick_period().is_none();
        // Breadth first from the initial vertices: each vertex's first edge
        // in and its initial vertex.
        let mut parent: Vec<Option<usize>> = vec![None; product.vertices.len()];
        let mut seen = vec![false; product.vertices.len()];
        let mut queue = VecDeque::new();
        for (index, vertex) in product.vertices.iter().enumerate() {
            if vertex.initial.is_some() {
                seen[index] = true;
                queue.push_back(index);
            }
        }
        let mut order = Vec::new();
        while let Some(at) = queue.pop_front() {
            order.push(at);
            for &index in &product.out[at] {
                let to = product.edges[index].to;
                if !seen[to] {
                    seen[to] = true;
                    parent[to] = Some(index);
                    queue.push_back(to);
                }
            }
        }
        let path_to = |mut at: usize| -> (usize, Vec<usize>) {
            let mut path = Vec::new();
            while let Some(index) = parent[at] {
                path.push(placed[index]);
                at = product.edges[index].from;
            }
            path.reverse();
            (at, path)
        };
        for &at in &order {
            self.poll()?;
            let vertex = &product.vertices[at];
            if vertex.tail {
                continue;
            }
            let idles = if dense {
                let timed = self.timed;
                let read = timed.is_quiescent(&vertex.state, self.ctx_mut());
                self.timed(read)? && self.elapses(&vertex.state)?
            } else {
                self.steps_for(&vertex.state)?.is_empty()
            };
            if idles {
                let (start, path) = path_to(at);
                let node = at;
                return Ok(Some(DivergenceWitness {
                    start,
                    path,
                    target: if dense {
                        DivergentTarget::Quiescent(node)
                    } else {
                        DivergentTarget::Terminal(node)
                    },
                }));
            }
        }
        // A cycle through an edge that lets time advance.
        let adjacency: Vec<Vec<usize>> = product
            .out
            .iter()
            .map(|out| out.iter().map(|&index| product.edges[index].to).collect())
            .collect();
        let component_of = component_numbers(&adjacency, &mut || self.poll())?;
        for &at in &order {
            for &index in &product.out[at] {
                let edge = product.edges[index];
                if component_of[edge.from] != component_of[edge.to] {
                    continue;
                }
                let advances = match edge.via {
                    Via::Diverge => true,
                    Via::Step { step, .. } if !dense => {
                        let steps = self.steps_for(&product.vertices[edge.from].state)?;
                        let operation = steps
                            .get(step)
                            .ok_or(ZoneCheckRefusal::Fault("edge-step"))?
                            .operation()
                            .to_owned();
                        self
                            .timed
                            .tick_of(&operation)
                            .is_some_and(|period| !not_positive(period))
                    }
                    _ => false,
                };
                if !advances {
                    continue;
                }
                let back = back_within(product, &component_of, edge.to, edge.from)
                    .ok_or(ZoneCheckRefusal::Fault("admitted-cycle"))?;
                let (start, path) = path_to(edge.from);
                let mut cycle = vec![placed[index]];
                cycle.extend(back.into_iter().map(|index| placed[index]));
                return Ok(Some(DivergenceWitness {
                    start,
                    path,
                    target: DivergentTarget::Cycle(cycle),
                }));
            }
        }
        Ok(None)
    }
}

/// The semantic non-Zeno finding for a liveness product, independent of
/// whether its certificate is later materialized.
pub(super) fn non_zeno(proofs: &[InstanceProof], required: bool) -> Option<NonZeno> {
    required.then(|| {
        if proofs.iter().any(has_accepting_cycle_without_divergence) {
            NonZeno::Assumed
        } else {
            NonZeno::NotRequired
        }
    })
}

/// Whether this instance has a fair accepting cycle when the divergence
/// acceptance set is omitted, but the position set remains required.
fn has_accepting_cycle_without_divergence(proof: &InstanceProof) -> bool {
    lacks_only(&proof.analyses, proof.automaton_sets, |vertex| {
        proof
            .product
            .vertices
            .get(vertex)
            .is_some_and(|state| state.positioned)
    })
}

/// Whether a component among `analyses` or in their refinements lacks
/// acceptance set `set` and holds a vertex `positioned` admits. Components
/// are read depth first, a component before its refinement, and the read
/// stops at the first such one; the walk keeps its own stack, so a
/// refinement of any depth is read on a small fixed native stack.
fn lacks_only(analyses: &[Analysis], set: usize, positioned: impl Fn(usize) -> bool) -> bool {
    Analysis::steps(analyses).any(|step| match step {
        FairnessRefinementStep::Enter(analysis) => {
            matches!(analysis.outcome(), Outcome::MissingAcceptance { set: lacked } if *lacked == set)
                && analysis
                    .vertices()
                    .iter()
                    .any(|vertex| positioned(vertex.index()))
        }
        FairnessRefinementStep::Leave(_) => false,
    })
}

/// A shortest path of product edges from `start` to `end` inside their
/// strongly connected component.
fn back_within(
    product: &Product,
    component_of: &[usize],
    start: usize,
    end: usize,
) -> Option<Vec<usize>> {
    let component = component_of[start];
    let mut first: BTreeMap<usize, usize> = BTreeMap::new();
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([start]);
    while let Some(at) = queue.pop_front() {
        if at == end {
            let mut path = Vec::new();
            let mut back = at;
            while back != start {
                let index = *first.get(&back)?;
                path.push(index);
                back = product.edges[index].from;
            }
            path.reverse();
            return Some(path);
        }
        for &index in &product.out[at] {
            let to = product.edges[index].to;
            if component_of[to] == component && seen.insert(to) {
                first.insert(to, index);
                queue.push_back(to);
            }
        }
    }
    None
}

/// Number `analyses`, components of `proof`'s product, into `into`
/// topologically, ties broken by least vertex, each with its reason; a
/// strong component's reason holds its refinement numbered the same way.
/// `poll` runs before each component and stops the numbering with its halt.
///
/// The numberings open at once, one per refinement level on the current
/// path, are held on an explicit heap stack, so a refinement of any depth is
/// numbered on a small fixed native stack. On a halt, `into` holds what was
/// numbered at its own level before it.
fn numbered(
    analyses: &[Analysis],
    proof: &InstanceProof,
    offset: usize,
    into: &mut Components,
    poll: &dyn Fn() -> Result<(), Halt>,
) -> Result<(), Halt> {
    let order = component_order(analyses, proof)?;
    let root = Numbering {
        analyses,
        order: order.into_iter(),
        into: std::mem::replace(
            into,
            Components {
                numbering: Vec::new(),
                reasons: Vec::new(),
            },
        ),
        strong: None,
    };
    let mut open = vec![root];
    let result = number_open(&mut open, proof, offset, poll);
    if let Some(root) = open.into_iter().next() {
        *into = root.into;
    }
    result
}

/// One list of analyses [`numbered`] is numbering: the components still to
/// number in order, the numbering so far, and the strong component whose
/// refinement is open above it.
struct Numbering<'a> {
    analyses: &'a [Analysis],
    order: std::vec::IntoIter<usize>,
    into: Components,
    /// The index in `analyses` of the strong component whose refinement is
    /// being numbered above this level.
    strong: Option<usize>,
}

/// Number every level of `open` to the end, the root level last. The root
/// stays on `open` when this returns, so its numbering can be handed back.
fn number_open(
    open: &mut Vec<Numbering<'_>>,
    proof: &InstanceProof,
    offset: usize,
    poll: &dyn Fn() -> Result<(), Halt>,
) -> Result<(), Halt> {
    loop {
        let Some(level) = open.last_mut() else {
            return Err(ZoneCheckRefusal::Fault("component-numbering").into());
        };
        let Some(index) = level.order.next() else {
            if open.len() == 1 {
                return Ok(());
            }
            let Some(done) = open.pop() else {
                return Err(ZoneCheckRefusal::Fault("component-numbering").into());
            };
            let Some(parent) = open.last_mut() else {
                return Err(ZoneCheckRefusal::Fault("component-numbering").into());
            };
            let analyses = parent.analyses;
            let Some(Outcome::UnfairStrong { constraints, .. }) = parent
                .strong
                .take()
                .and_then(|at| analyses.get(at))
                .map(Analysis::outcome)
            else {
                return Err(ZoneCheckRefusal::Fault("component-reason").into());
            };
            let reason = ComponentReason::Strong {
                constraints: constraints
                    .iter()
                    .map(|&constraint| member(proof, constraint))
                    .collect::<Result<_, _>>()?,
                nested: Box::new(done.into),
            };
            parent.into.reasons.push(reason);
            continue;
        };
        poll()?;
        let analyses = level.analyses;
        let number = level.into.reasons.len();
        for vertex in analyses[index].vertices() {
            level.into.numbering[offset + vertex.index()] = Some(number);
        }
        match leaf_reason(&analyses[index], proof)? {
            Some(reason) => level.into.reasons.push(reason),
            None => {
                let sub = analyses[index].refinement();
                let total = level.into.numbering.len();
                let order = component_order(sub, proof)?;
                level.strong = Some(index);
                open.push(Numbering {
                    analyses: sub,
                    order: order.into_iter(),
                    into: Components {
                        numbering: vec![None; total],
                        reasons: Vec::new(),
                    },
                    strong: None,
                });
            }
        }
    }
}

/// The order [`numbered`] numbers `analyses` in: topological over `proof`'s
/// product edges between them, ties broken by least vertex.
fn component_order(analyses: &[Analysis], proof: &InstanceProof) -> Result<Vec<usize>, Halt> {
    let mut component_of: BTreeMap<usize, usize> = BTreeMap::new();
    for (index, analysis) in analyses.iter().enumerate() {
        for vertex in analysis.vertices() {
            component_of.insert(vertex.index(), index);
        }
    }
    let count = analyses.len();
    let mut later: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); count];
    let mut before = vec![0_usize; count];
    for edge in &proof.product.edges {
        if let (Some(&from), Some(&to)) = (component_of.get(&edge.from), component_of.get(&edge.to))
        {
            if from != to && later[from].insert(to) {
                before[to] += 1;
            }
        }
    }
    let least = |index: usize| {
        analyses[index]
            .vertices()
            .iter()
            .map(|vertex| vertex.index())
            .min()
            .unwrap_or(usize::MAX)
    };
    let mut ready: BTreeSet<(usize, usize)> = (0..count)
        .filter(|&index| before[index] == 0)
        .map(|index| (least(index), index))
        .collect();
    let mut order = Vec::with_capacity(count);
    while let Some(next) = ready.pop_first() {
        let (_, index) = next;
        order.push(index);
        for &to in &later[index] {
            before[to] -= 1;
            if before[to] == 0 {
                ready.insert((least(to), to));
            }
        }
    }
    if order.len() != count {
        return Err(ZoneCheckRefusal::Fault("component-order").into());
    }
    Ok(order)
}

/// The clause's member for kernel fairness constraint `constraint`.
fn member(proof: &InstanceProof, constraint: usize) -> Result<FairnessMember, Halt> {
    proof
        .members
        .get(constraint)
        .cloned()
        .ok_or_else(|| ZoneCheckRefusal::Fault("fairness-member").into())
}

/// Why `analysis`'s component holds no fair accepting cycle, or `None` for
/// a strong component, whose reason holds its numbered refinement.
fn leaf_reason(
    analysis: &Analysis,
    proof: &InstanceProof,
) -> Result<Option<ComponentReason>, Halt> {
    Ok(Some(match analysis.outcome() {
        Outcome::Trivial => ComponentReason::Acyclic,
        Outcome::MissingAcceptance { set } => {
            let sets = proof.automaton_sets;
            ComponentReason::Lacks(match set {
                set if *set < sets => AcceptanceSet::Automaton(*set),
                set if *set == sets => AcceptanceSet::Divergence,
                set if *set == sets + 1 => AcceptanceSet::Position,
                _ => return Err(ZoneCheckRefusal::Fault("acceptance-set").into()),
            })
        }
        Outcome::UnfairWeak { constraint } => ComponentReason::Weak(member(proof, *constraint)?),
        Outcome::UnfairStrong { .. } => return Ok(None),
        // A timed clause's fairness has no visibility constraint, and a
        // `Holds` no fair component.
        Outcome::UnfairVisibility { .. } | Outcome::Fair => {
            return Err(ZoneCheckRefusal::Fault("component-reason").into())
        }
    }))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use filament_exact::Cancel;
    use fsl_eval::fairness::{analyze, Constraint, EdgeLabel, Graph, Identity, Vertex};
    use ix_trace_rs::trace;

    use super::*;

    /// The recursive read [`lacks_only`] replaces, kept as its oracle.
    fn lacks_only_recursive(
        analyses: &[Analysis],
        set: usize,
        positioned: &dyn Fn(usize) -> bool,
    ) -> bool {
        analyses.iter().any(|analysis| match analysis.outcome() {
            Outcome::MissingAcceptance { set: lacked } if *lacked == set => analysis
                .vertices()
                .iter()
                .any(|vertex| positioned(vertex.index())),
            Outcome::UnfairStrong { sub, .. } | Outcome::UnfairVisibility { sub, .. } => {
                lacks_only_recursive(sub, set, positioned)
            }
            Outcome::Trivial
            | Outcome::MissingAcceptance { .. }
            | Outcome::UnfairWeak { .. }
            | Outcome::Fair => false,
        })
    }

    /// The recursive numbering [`numbered`] replaces, kept as its oracle.
    fn numbered_recursive(
        analyses: &[Analysis],
        proof: &InstanceProof,
        offset: usize,
        into: &mut Components,
    ) -> Result<(), Halt> {
        let order = component_order(analyses, proof)?;
        for index in order {
            let number = into.reasons.len();
            for vertex in analyses[index].vertices() {
                into.numbering[offset + vertex.index()] = Some(number);
            }
            let reason = reason_recursive(&analyses[index], proof, offset, into.numbering.len())?;
            into.reasons.push(reason);
        }
        Ok(())
    }

    fn reason_recursive(
        analysis: &Analysis,
        proof: &InstanceProof,
        offset: usize,
        total: usize,
    ) -> Result<ComponentReason, Halt> {
        if let Some(reason) = leaf_reason(analysis, proof)? {
            return Ok(reason);
        }
        let Outcome::UnfairStrong { constraints, sub } = analysis.outcome() else {
            unreachable!("only a strong component has no leaf reason")
        };
        let mut nested = Components {
            numbering: vec![None; total],
            reasons: Vec::new(),
        };
        numbered_recursive(sub, proof, offset, &mut nested)?;
        Ok(ComponentReason::Strong {
            constraints: constraints
                .iter()
                .map(|&constraint| member(proof, constraint))
                .collect::<Result<_, _>>()?,
            nested: Box::new(nested),
        })
    }

    fn identity(index: usize) -> Identity {
        Identity::new(u64::try_from(index).expect("fits"))
    }

    fn proof(analyses: Vec<Analysis>, members: usize, automaton_sets: usize) -> InstanceProof {
        InstanceProof {
            product: Product::default(),
            analyses,
            members: (0..members)
                .map(|constraint| FairnessMember {
                    constraint,
                    transition: None,
                })
                .collect(),
            automaton_sets,
            bounds: Vec::new(),
        }
    }

    fn halt_text(halt: Halt) -> String {
        match halt {
            Halt::Refusal(refusal) => format!("{refusal:?}"),
            Halt::Outcome(_) => "outcome".to_owned(),
        }
    }

    /// The numbering of `proof`'s analyses over `vertices` vertices by
    /// `number`, with the error as text.
    fn numbering(
        proof: &InstanceProof,
        vertices: usize,
        number: impl Fn(&InstanceProof, &mut Components) -> Result<(), Halt>,
    ) -> (Components, Result<(), String>) {
        let mut into = Components {
            numbering: vec![None; vertices],
            reasons: Vec::new(),
        };
        let result = number(proof, &mut into).map_err(halt_text);
        (into, result)
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    /// The heap-stack numbering and read equal the recursive ones on the
    /// witness trees of random graphs: the same numbering and nested reasons,
    /// the same refusal (an unknown member or acceptance set, a visibility or
    /// fair component) with the same partial numbering left in `into`, and
    /// the same answer on which components lack the divergence set.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn numbering_and_read_match_the_recursive_ones() {
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        let (mut nested, mut refused, mut found) = (0, 0, 0);
        for _ in 0..4500 {
            let count = 1 + rng.below(7);
            let identities = 1 + rng.below(4);
            let mut graph = Graph::new();
            let vertices: Vec<Vertex> = (0..count)
                .map(|_| {
                    let enabled: Vec<Identity> = (0..identities)
                        .filter(|_| rng.below(2) == 0)
                        .map(identity)
                        .collect();
                    graph.add_vertex(enabled)
                })
                .collect();
            for _ in 0..rng.below(3 * count + 1) {
                let from = vertices[rng.below(count)];
                let to = vertices[rng.below(count)];
                let label = EdgeLabel::Transition(identity(rng.below(identities)));
                graph
                    .add_edge(from, to, label)
                    .expect("both vertices exist");
            }
            for _ in 0..rng.below(3) {
                let set: Vec<Vertex> = vertices
                    .iter()
                    .copied()
                    .filter(|_| rng.below(3) != 0)
                    .collect();
                graph.add_acceptance_set(set).expect("known vertices");
            }
            let constraints: Vec<Constraint> = (0..rng.below(4))
                .map(|_| {
                    let members = [identity(rng.below(identities))];
                    if rng.below(3) == 0 {
                        Constraint::weak(members)
                    } else {
                        Constraint::strong(members)
                    }
                })
                .collect();
            let all: BTreeSet<Vertex> = vertices.iter().copied().collect();
            let analyses = analyze(&graph, &all, &constraints, &Cancel::new())
                .expect("a known vertex set is analysed");
            let members = if rng.below(6) == 0 {
                rng.below(constraints.len() + 1)
            } else {
                constraints.len()
            };
            let proof = proof(analyses, members, rng.below(3));
            let (expected, expected_result) = numbering(&proof, count, |proof, into| {
                numbered_recursive(&proof.analyses, proof, 0, into)
            });
            let (actual, actual_result) = numbering(&proof, count, |proof, into| {
                numbered(&proof.analyses, proof, 0, into, &|| Ok(()))
            });
            assert_eq!(actual_result, expected_result);
            assert_eq!(actual, expected);
            nested += usize::from(
                expected
                    .reasons
                    .iter()
                    .any(|reason| matches!(reason, ComponentReason::Strong { .. })),
            );
            refused += usize::from(expected_result.is_err());
            let positioned: Vec<bool> = (0..count).map(|_| rng.below(2) == 0).collect();
            let at = |vertex: usize| positioned.get(vertex).copied().unwrap_or(false);
            for set in 0..3 {
                let lacks = lacks_only_recursive(&proof.analyses, set, &at);
                assert_eq!(lacks_only(&proof.analyses, set, at), lacks);
                found += usize::from(lacks);
            }
        }
        assert!(nested > 100, "the generator nests strong reasons: {nested}");
        assert!(refused > 100, "the generator exercises refusals: {refused}");
        assert!(
            found > 100,
            "the generator finds lacking components: {found}"
        );
    }

    /// A halt from the poll stops the numbering before the component it
    /// polled for, leaving the components numbered before it at the root.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_poll_halt_stops_the_numbering_where_it_was_raised() {
        let mut graph = Graph::new();
        let vertices: Vec<Vertex> = (0..3).map(|_| graph.add_vertex([])).collect();
        let all: BTreeSet<Vertex> = vertices.iter().copied().collect();
        let analyses = analyze(&graph, &all, &[], &Cancel::new()).expect("analysed");
        assert_eq!(analyses.len(), 3);
        let proof = proof(analyses, 0, 0);
        let polls = std::cell::Cell::new(0);
        let (into, result) = numbering(&proof, 3, |proof, into| {
            numbered(&proof.analyses, proof, 0, into, &|| {
                polls.set(polls.get() + 1);
                if polls.get() == 3 {
                    Err(ZoneCheckRefusal::Fault("polled").into())
                } else {
                    Ok(())
                }
            })
        });
        assert_eq!(
            result,
            Err(format!("{:?}", ZoneCheckRefusal::Fault("polled")))
        );
        assert_eq!(
            into.reasons,
            [ComponentReason::Acyclic, ComponentReason::Acyclic]
        );
    }

    /// Refinement levels of the deep input. Each level of the fairness
    /// filter rereads the whole remaining component against every
    /// constraint, so building the witness tree costs on the order of
    /// `LEVELS^3` reads; 2,000 levels are far past what the recursive walks
    /// fit in 512 KiB and still a few seconds of filter work.
    const LEVELS: usize = 2_000;

    /// Vertices `0..=levels` on a chain with an edge each way between
    /// neighbours and a loop on the last; strong constraint `k` is enabled
    /// at vertex `k` and taken only by the edge into it, and every vertex
    /// but the last is in the one acceptance set. The filter refines one
    /// vertex away per level, and the last level is the looping last vertex,
    /// which lacks that set.
    fn refining_chain(levels: usize) -> (Graph, Vec<Constraint>) {
        let mut graph = Graph::new();
        let vertices: Vec<Vertex> = (0..=levels)
            .map(|index| graph.add_vertex([identity(index)]))
            .collect();
        let back = EdgeLabel::Transition(identity(levels + 1));
        for pair in vertices.windows(2) {
            let [from, to] = pair else {
                unreachable!("windows of two")
            };
            graph
                .add_edge(*from, *to, EdgeLabel::Transition(identity(to.index())))
                .expect("both vertices exist");
            graph
                .add_edge(*to, *from, back)
                .expect("both vertices exist");
        }
        graph
            .add_edge(vertices[levels], vertices[levels], back)
            .expect("the last vertex exists");
        graph
            .add_acceptance_set(vertices[..levels].iter().copied())
            .expect("known vertices");
        let constraints = (0..levels)
            .map(|index| Constraint::strong([identity(index)]))
            .collect();
        (graph, constraints)
    }

    /// A witness tree `LEVELS` deep is numbered and read on a 512 KiB stack:
    /// each level's reason is strong on its own constraint and holds the next
    /// level's numbering, the last lacks the acceptance set, and the read
    /// finds that last component only when its vertex is positioned.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_deep_refinement_is_numbered_and_read_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let (graph, constraints) = refining_chain(LEVELS);
                let all: BTreeSet<Vertex> = graph.vertices().collect();
                let analyses = analyze(&graph, &all, &constraints, &Cancel::new())
                    .expect("the chain is analysed");
                let proof = proof(analyses, LEVELS, 1);
                assert!(lacks_only(&proof.analyses, 0, |vertex| vertex == LEVELS));
                assert!(!lacks_only(&proof.analyses, 0, |vertex| vertex != LEVELS));
                let (into, result) = numbering(&proof, LEVELS + 1, |proof, into| {
                    numbered(&proof.analyses, proof, 0, into, &|| Ok(()))
                });
                assert_eq!(result, Ok(()));
                let mut level = 0;
                let mut at = &into;
                loop {
                    assert_eq!(at.reasons.len(), 1, "level {level}");
                    match &at.reasons[0] {
                        ComponentReason::Strong {
                            constraints,
                            nested,
                        } => {
                            assert_eq!(constraints[0].constraint, level);
                            assert_eq!(at.numbering[level], Some(0));
                            at = nested;
                            level += 1;
                        }
                        ComponentReason::Lacks(AcceptanceSet::Automaton(0)) => break,
                        other => panic!("unexpected reason at level {level}: {other:?}"),
                    }
                }
                assert_eq!(level, LEVELS);
            })
            .expect("the thread starts")
            .join()
            .expect("no overflow or panic on a 512 KiB stack");
    }
}
