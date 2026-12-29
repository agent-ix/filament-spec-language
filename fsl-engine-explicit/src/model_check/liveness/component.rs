// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-339 "Producer" (FR-126 "Certificates"): the component certificate of a
//! liveness run that found no fair accepting component.
//!
//! The closure lists every explored product state, written as the core's
//! checker will recompute it: the model state's state key and canonical key
//! of its automaton state in the key context of its instance. The
//! components are the strongly connected components the fairness kernels
//! decomposed each binding's graph into, with the witness the filter found
//! for each, listed in FR-126 AC-18's topological order: bindings in
//! canonical instance order, and within a binding (and within each `sub`
//! list) the unlisted component with the least vertex index whose
//! predecessors are all listed comes next.
//!
//! The constraints the witnesses index are resolved once over the
//! transitions of every binding, ascending by their FR-101 canonical bytes,
//! the order the checker resolves them in.

use super::*;

use fsl_eval::fairness::{is_live, GraphView, Outcome as Found};
use fsl_replay_base::model_check::item::Translation;
use fsl_replay_base::proof_result::proof_certificate::{
    ClosureCertificate, Component, ComponentCertificate, ComponentWitness, ProductStateRef,
};
use ix_trace_rs::implements;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

/// One binding's product states written as the checker writes them.
type Refs = Vec<ProductStateRef>;

struct ProductRefs {
    states: Refs,
    #[cfg(feature = "engine-probe")]
    memo: ProductRefMemoMetrics,
}

#[cfg(feature = "engine-probe")]
struct ProductRefMemoMetrics {
    cache_capacity_slots: usize,
    cache_key_bytes: usize,
    distinct_state_ids: usize,
    reused_state_id_occurrences: usize,
    memoized_state_ids: usize,
}

/// The instances of a certified run, or the cancellation that stopped their
/// translation, which stops the run as one in the search does.
fn certified_instances(
    instances: Result<Vec<Instance>, ItemRefusal>,
) -> Result<Result<Vec<Instance>, CancelCause>, ModelCheckRefusal> {
    match instances {
        Ok(instances) => Ok(Ok(instances)),
        Err(ItemRefusal::Automaton(fsl_eval::automaton::AutomatonError::Cancelled(source))) => {
            Ok(Err(source))
        }
        Err(refusal) => Err(ModelCheckRefusal::Item(refusal)),
    }
}

fn assemble_component_certificate(
    refs: Vec<Refs>,
    components: Vec<Component>,
) -> ComponentCertificate {
    let mut states: Vec<ProductStateRef> = refs.into_iter().flatten().collect();
    states.sort();
    states.dedup();
    ComponentCertificate {
        closure: ClosureCertificate { states },
        components,
    }
}

fn emitted_automaton_keys(certificate: &ComponentCertificate) -> BTreeSet<Vec<u8>> {
    certificate
        .closure
        .states
        .iter()
        .map(|state| state.automaton_state.as_bytes().to_vec())
        .collect()
}

#[cfg(test)]
mod emitted_key_tests {
    use super::emitted_automaton_keys;
    use fsl_eval::automaton::AutomatonStateKey;
    use fsl_eval::simulation::StateKey;
    use fsl_replay_base::proof_result::proof_certificate::{
        ClosureCertificate, ComponentCertificate, ProductStateRef,
    };
    use std::collections::BTreeSet;

    #[test]
    fn all_unique_emitted_product_refs_report_every_canonical_key() {
        let certificate = ComponentCertificate {
            closure: ClosureCertificate {
                states: ["alpha", "beta", "gamma"]
                    .into_iter()
                    .enumerate()
                    .map(|(index, automaton)| ProductStateRef {
                        model_state: StateKey::from_canonical_bytes(index.to_be_bytes().to_vec()),
                        automaton_state: AutomatonStateKey::imported(automaton.as_bytes().to_vec()),
                    })
                    .collect(),
            },
            components: Vec::new(),
        };

        assert_eq!(
            emitted_automaton_keys(&certificate),
            BTreeSet::from([b"alpha".to_vec(), b"beta".to_vec(), b"gamma".to_vec()])
        );
    }

    #[cfg(feature = "handoff-allocation")]
    #[test]
    fn component_handoff_measurement_excludes_post_handoff_key_diagnostics() {
        use super::assemble_component_certificate;
        use crate::model_check::probe::measure_handoff;

        let refs = (0_usize..128)
            .map(|index| ProductStateRef {
                model_state: StateKey::from_canonical_bytes(index.to_be_bytes().to_vec()),
                automaton_state: AutomatonStateKey::imported(vec![index as u8; 4096]),
            })
            .collect();
        let (certificate, handoff_peak) =
            measure_handoff(|| assemble_component_certificate(vec![refs], Vec::new()));
        let (diagnostic_keys, diagnostic_peak) =
            measure_handoff(|| emitted_automaton_keys(&certificate));

        assert_eq!(diagnostic_keys.len(), 128);
        assert!(diagnostic_peak > handoff_peak);
    }
}

fn reusable_state_id_summary<StateId: Copy + Eq + Hash>(
    state_id_occurrences: HashMap<StateId, usize>,
) -> (HashSet<StateId>, usize, usize) {
    let distinct_state_ids = state_id_occurrences.len();
    let mut reused_state_ids = HashSet::new();
    let mut reused_state_id_occurrences = 0usize;
    for (state_id, count) in state_id_occurrences {
        if count > 1 {
            reused_state_ids.insert(state_id);
            reused_state_id_occurrences = reused_state_id_occurrences.saturating_add(count - 1);
        }
    }
    (
        reused_state_ids,
        distinct_state_ids,
        reused_state_id_occurrences,
    )
}

#[cfg(test)]
mod memo_tests {
    use super::reusable_state_id_summary;
    use std::collections::{HashMap, HashSet};

    #[test]
    fn unique_state_ids_are_not_retained_as_key_memo_entries() {
        let (reused, distinct, repeated_occurrences) =
            reusable_state_id_summary(HashMap::from([(1, 1), (2, 1), (3, 1)]));
        assert_eq!(reused, HashSet::new());
        assert_eq!(distinct, 3);
        assert_eq!(repeated_occurrences, 0);
    }

    #[test]
    fn repeated_state_ids_are_the_only_key_memo_entries() {
        let (reused, distinct, repeated_occurrences) =
            reusable_state_id_summary(HashMap::from([(1, 1), (2, 3), (3, 2)]));
        assert_eq!(reused, HashSet::from([2, 3]));
        assert_eq!(distinct, 3);
        assert_eq!(repeated_occurrences, 3);
    }
}

#[cfg(feature = "engine-probe")]
fn component_certificate_vec_capacity_slots(certificate: &ComponentCertificate) -> usize {
    let mut capacity_slots = certificate.closure.states.capacity();
    let mut pending = vec![&certificate.components];
    while let Some(components) = pending.pop() {
        capacity_slots = capacity_slots.saturating_add(components.capacity());
        for component in components {
            capacity_slots = capacity_slots.saturating_add(component.states.capacity());
            match &component.witness {
                ComponentWitness::UnfairVisibility { constraints, sub }
                | ComponentWitness::UnfairStrong { constraints, sub } => {
                    capacity_slots = capacity_slots.saturating_add(constraints.capacity());
                    pending.push(sub);
                }
                ComponentWitness::Trivial
                | ComponentWitness::MissingAcceptance { .. }
                | ComponentWitness::UnfairWeak { .. } => {}
            }
        }
    }
    capacity_slots
}

#[cfg(all(test, feature = "engine-probe"))]
mod capacity_tests {
    use super::{component_certificate_vec_capacity_slots, Component, ComponentWitness};
    use fsl_replay_base::proof_result::proof_certificate::{
        ClosureCertificate, ComponentCertificate,
    };

    #[test]
    fn component_certificate_handoff_capacity_count_includes_nested_states_and_witness_vectors() {
        let child_states = Vec::with_capacity(3);
        let child_states_capacity = child_states.capacity();
        let child = Component {
            states: child_states,
            witness: ComponentWitness::Trivial,
        };
        let sub = vec![child];
        let sub_capacity = sub.capacity();
        let constraints = Vec::with_capacity(4);
        let constraints_capacity = constraints.capacity();
        let root_states = Vec::with_capacity(2);
        let root_states_capacity = root_states.capacity();
        let root = Component {
            states: root_states,
            witness: ComponentWitness::UnfairStrong { constraints, sub },
        };
        let components = vec![root];
        let components_capacity = components.capacity();
        let states = Vec::with_capacity(5);
        let states_capacity = states.capacity();
        let certificate = ComponentCertificate {
            closure: ClosureCertificate { states },
            components,
        };

        assert_eq!(
            component_certificate_vec_capacity_slots(&certificate),
            child_states_capacity
                + sub_capacity
                + constraints_capacity
                + root_states_capacity
                + components_capacity
                + states_capacity
        );
    }
}

impl<S: LiveSubject> Run<'_, S> {
    /// The component certificate of the fully explored `explored` products,
    /// one per binding in canonical instance order; the cancellation that
    /// stopped the fairness analysis instead.
    #[implements("FR-126-AC-18", "FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn component_certificate(
        &self,
        explored: &[Explored<'_, S>],
        ctx: &EvalContext<'_>,
    ) -> Result<Result<ComponentCertificate, CancelCause>, ModelCheckRefusal> {
        let instances = match certified_instances((self.certify.instances)(ctx))? {
            Ok(instances) => instances,
            Err(source) => return Ok(Err(source)),
        };
        if instances.len() != explored.len() {
            return Err(fault("every-binding-is-an-instance"));
        }
        let build = || self.component_certificate_parts(explored, &instances, ctx);
        #[cfg(feature = "engine-probe")]
        if let Some(probe) = self.request.probe {
            #[cfg(feature = "handoff-allocation")]
            let (parts, build_peak) = {
                let (parts, peak) = super::super::probe::measure_handoff(build);
                (parts, Some(peak))
            };
            #[cfg(not(feature = "handoff-allocation"))]
            let (parts, build_peak) = (build(), None);
            let (binding_refs, components) = match parts? {
                Ok(parts) => parts,
                Err(source) => return Ok(Err(source)),
            };

            // Probe maps and copied canonical keys are diagnostic work. Build
            // them after measuring production graph and component work.
            for product_refs in &binding_refs {
                let model_keys: BTreeSet<Vec<u8>> = product_refs
                    .states
                    .iter()
                    .map(|state| state.model_state.as_bytes().to_vec())
                    .collect();
                let automaton_keys: BTreeSet<Vec<u8>> = product_refs
                    .states
                    .iter()
                    .map(|state| state.automaton_state.as_bytes().to_vec())
                    .collect();
                probe.liveness_model_keys(&model_keys);
                probe.liveness_binding_automaton_keys(&automaton_keys);
                probe.liveness_automaton_memo(
                    product_refs.states.len(),
                    product_refs.memo.cache_capacity_slots,
                    product_refs.memo.cache_key_bytes,
                    product_refs.states.capacity(),
                    product_refs.memo.distinct_state_ids,
                    product_refs.memo.reused_state_id_occurrences,
                    product_refs.memo.memoized_state_ids,
                );
            }

            #[cfg(feature = "handoff-allocation")]
            let (certificate, assembly_peak) = {
                let (certificate, peak) = super::super::probe::measure_handoff(|| {
                    assemble_component_certificate(
                        binding_refs
                            .into_iter()
                            .map(|product_refs| product_refs.states)
                            .collect(),
                        components,
                    )
                });
                (certificate, Some(peak))
            };
            #[cfg(not(feature = "handoff-allocation"))]
            let (certificate, assembly_peak) = (
                assemble_component_certificate(
                    binding_refs
                        .into_iter()
                        .map(|product_refs| product_refs.states)
                        .collect(),
                    components,
                ),
                None,
            );

            let emitted_keys = emitted_automaton_keys(&certificate);
            probe.liveness_emitted_automaton_keys(&emitted_keys);
            let peak = match (build_peak, assembly_peak) {
                (Some(build), Some(assembly)) => Some(build.max(assembly)),
                _ => None,
            };
            probe.liveness_component_handoff(
                peak,
                component_certificate_vec_capacity_slots(&certificate),
            );
            return Ok(Ok(certificate));
        }
        match build()? {
            Ok((binding_refs, components)) => Ok(Ok(assemble_component_certificate(
                binding_refs
                    .into_iter()
                    .map(|product_refs| product_refs.states)
                    .collect(),
                components,
            ))),
            Err(source) => Ok(Err(source)),
        }
    }

    fn component_certificate_parts(
        &self,
        explored: &[Explored<'_, S>],
        instances: &[Instance],
        ctx: &EvalContext<'_>,
    ) -> Result<Result<(Vec<ProductRefs>, Vec<Component>), CancelCause>, ModelCheckRefusal> {
        let mut refs = Vec::with_capacity(explored.len());
        for (run, instance) in explored.iter().zip(instances) {
            refs.push(self.product_refs(run, instance)?);
        }
        let universe = self.universe(explored)?;
        let identity = |transition: &Tr<S>| {
            let key = self
                .system
                .encoded_transition_key(transition, self.request.limits.identity)?;
            universe
                .identities
                .get(&key)
                .copied()
                .ok_or_else(|| fault("every-seen-transition-is-numbered"))
        };
        let constraints =
            self.system
                .constraints(self.recorded_fairness(), &universe.transitions, &identity)?;
        let mut components = Vec::new();
        for (run, refs) in explored.iter().zip(&refs) {
            let graph = fair_product_graph(run, &identity)?;
            let all: BTreeSet<Vertex> = (0..graph.vertex_count()).map(Vertex::new).collect();
            let analyses = match analyze(&graph, &all, &constraints, ctx.bounds().cancel()) {
                Ok(analyses) => analyses,
                Err(FairnessError::Cancelled) => {
                    return match ctx.bounds().cancel().cause() {
                        Some(source) => Ok(Err(source)),
                        None => Err(fault("a-cancelled-run-has-a-cause")),
                    }
                }
                Err(FairnessError::UnknownVertex { .. } | FairnessError::EmptyLoop) => {
                    return Err(fault("the-fairness-graph-is-built-from-retained-states"))
                }
            };
            components.extend(listed(&graph, &analyses, &refs.states)?);
        }
        Ok(Ok((refs, components)))
    }

    /// The product states of `run`, indexed as its graph's vertices.
    #[implements("FR-126-AC-18", "FR-101-AC-2")]
    fn product_refs(
        &self,
        run: &Explored<'_, S>,
        instance: &Instance,
    ) -> Result<ProductRefs, ModelCheckRefusal> {
        let Translation::Liveness(translation) = &instance.translation else {
            return Err(fault("a-liveness-instance-has-a-liveness-translation"));
        };
        let keys = translation.keys();
        let mut state_id_occurrences = HashMap::<fsl_eval::automaton::StateId, usize>::new();
        for state in run.graph.states() {
            if let Property::After(at) = &state.reconstruction.property {
                let count = state_id_occurrences.entry(*at).or_default();
                *count = count.saturating_add(1);
            }
        }
        let (reused_state_ids, distinct_state_ids, reused_state_id_occurrences) =
            reusable_state_id_summary(state_id_occurrences);
        let memoized_state_ids = reused_state_ids.len();
        let mut automaton_keys = HashMap::<
            fsl_eval::automaton::StateId,
            fsl_eval::automaton::AutomatonStateKey,
        >::with_capacity(memoized_state_ids);
        let refs = run
            .graph
            .states()
            .iter()
            .map(|state| {
                let Property::After(at) = &state.reconstruction.property else {
                    return Err(fault("a-proved-product-state-has-a-letter"));
                };
                let automaton_key = if !reused_state_ids.contains(at) {
                    let structural = {
                        let automaton = run.product.automaton.borrow();
                        automaton
                            .buchi_state(*at, keys.max_key_bytes())
                            .map_err(ModelCheckRefusal::Translation)?
                    };
                    keys.key(&structural)?
                } else if let Some(key) = automaton_keys.get(at) {
                    key.clone()
                } else {
                    let structural = {
                        let automaton = run.product.automaton.borrow();
                        automaton
                            .buchi_state(*at, keys.max_key_bytes())
                            .map_err(ModelCheckRefusal::Translation)?
                    };
                    let key = keys.key(&structural)?;
                    automaton_keys.insert(*at, key.clone());
                    key
                };
                Ok(ProductStateRef {
                    model_state: state.reconstruction.model_key.clone(),
                    automaton_state: automaton_key,
                })
            })
            .collect::<Result<Refs, _>>()?;
        #[cfg(feature = "engine-probe")]
        let memo = ProductRefMemoMetrics {
            cache_capacity_slots: automaton_keys.capacity(),
            cache_key_bytes: automaton_keys
                .values()
                .map(|key| key.as_bytes().len())
                .sum(),
            distinct_state_ids,
            reused_state_id_occurrences,
            memoized_state_ids,
        };
        Ok(ProductRefs {
            states: refs,
            #[cfg(feature = "engine-probe")]
            memo,
        })
    }

    /// The transitions of every binding's graph, ascending by canonical
    /// bytes, and the identity each carries.
    #[implements("FR-126-AC-18", "FR-259-AC-6", "FR-259-AC-7")]
    fn universe(&self, explored: &[Explored<'_, S>]) -> Result<Universe<S>, ModelCheckRefusal> {
        let mut seen: BTreeMap<Vec<u8>, Tr<S>> = BTreeMap::new();
        for run in explored {
            let graph = &run.graph;
            let edges = graph
                .edges()
                .iter()
                .filter_map(|edge| match graph.transition(edge)? {
                    ProductTransition::Model(transition) => Some(transition),
                    ProductTransition::TerminalStutter | ProductTransition::StutterClosure => None,
                });
            let enabled = graph.states().iter().flat_map(|state| {
                state.findings.iter().flat_map(|finding| match finding {
                    Finding::Enabled(enabled) => enabled.iter(),
                    _ => [].iter(),
                })
            });
            for transition in edges.chain(enabled) {
                seen.entry(
                    self.system
                        .encoded_transition_key(transition, self.request.limits.identity)?,
                )
                .or_insert_with(|| transition.clone());
            }
        }
        let identities = seen
            .keys()
            .enumerate()
            .map(|(index, key)| (key.clone(), Identity::new(widen(index))))
            .collect();
        Ok(Universe {
            transitions: seen.into_values().collect(),
            identities,
        })
    }
}

/// `analyses` as FR-126 AC-18's component list: each component's states
/// ascending, the components in topological order, each refining
/// component's `sub` list written the same way.
///
/// The lists open at once, one per refinement level on the current path,
/// are held on an explicit heap stack, so a refinement of any depth is
/// written on a small fixed native stack.
fn listed<G: GraphView>(
    graph: &G,
    analyses: &[Analysis],
    refs: &Refs,
) -> Result<Vec<Component>, ModelCheckRefusal> {
    let mut open = vec![Listing::new(graph, analyses)?];
    loop {
        let Some(top) = open.last_mut() else {
            return Err(fault("a-listing-is-open"));
        };
        let Some((_, index)) = top.ready.pop_first() else {
            if top.listed.len() != top.analyses.len() {
                return Err(fault("the-components-of-a-graph-are-acyclic"));
            }
            let Some(done) = open.pop() else {
                return Err(fault("a-listing-is-open"));
            };
            let Some(parent) = open.last_mut() else {
                return Ok(done.listed);
            };
            let Some(refining) = parent.refining.take() else {
                return Err(fault("a-sub-list-belongs-to-a-refining-component"));
            };
            let index = refining.index;
            parent.push(index, refining.with_sub(done.listed))?;
            continue;
        };
        let analyses = top.analyses;
        match written(&analyses[index], index, refs)? {
            Written::Done(component) => top.push(index, component)?,
            Written::Refines(refining, sub) => {
                top.refining = Some(refining);
                open.push(Listing::new(graph, sub)?);
            }
        }
    }
}

/// One list of analyses [`listed`] is writing: the topological order still
/// to take, the components written so far, and the refining component whose
/// `sub` list is open above it.
struct Listing<'a> {
    analyses: &'a [Analysis],
    /// The components each component's live edges lead to.
    successors: Vec<BTreeSet<usize>>,
    /// How many unlisted components lead to each component.
    waiting: Vec<usize>,
    /// The components whose predecessors are all listed, by least vertex.
    ready: BTreeSet<(Vertex, usize)>,
    listed: Vec<Component>,
    refining: Option<Refining>,
}

impl<'a> Listing<'a> {
    fn new<G: GraphView>(graph: &G, analyses: &'a [Analysis]) -> Result<Self, ModelCheckRefusal> {
        let scope: BTreeSet<Vertex> = analyses
            .iter()
            .flat_map(|analysis| analysis.vertices().iter().copied())
            .collect();
        let removed = analyses.first().map(Analysis::removed);
        let mut owner: BTreeMap<Vertex, usize> = BTreeMap::new();
        for (index, analysis) in analyses.iter().enumerate() {
            for vertex in analysis.vertices() {
                owner.insert(*vertex, index);
            }
        }
        let mut successors: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); analyses.len()];
        let mut waiting = vec![0_usize; analyses.len()];
        if let Some(removed) = removed {
            for (index, analysis) in analyses.iter().enumerate() {
                for vertex in analysis.vertices() {
                    for edge in graph.edges_from(*vertex) {
                        let Some(target) = owner.get(&edge.target).copied() else {
                            continue;
                        };
                        if target != index
                            && scope.contains(&edge.target)
                            && is_live(&edge, removed)
                            && successors[index].insert(target)
                        {
                            waiting[target] += 1;
                        }
                    }
                }
            }
        }
        let mut listing = Self {
            analyses,
            successors,
            waiting: Vec::new(),
            ready: BTreeSet::new(),
            listed: Vec::with_capacity(analyses.len()),
            refining: None,
        };
        for (index, count) in waiting.iter().enumerate() {
            if *count == 0 {
                listing.ready.insert((listing.least(index)?, index));
            }
        }
        listing.waiting = waiting;
        Ok(listing)
    }

    fn least(&self, index: usize) -> Result<Vertex, ModelCheckRefusal> {
        self.analyses[index]
            .vertices()
            .iter()
            .min()
            .copied()
            .ok_or_else(|| fault("a-component-has-a-vertex"))
    }

    /// List `component`, the component of `analyses[index]`, and make ready
    /// the components it was the last unlisted predecessor of.
    fn push(&mut self, index: usize, component: Component) -> Result<(), ModelCheckRefusal> {
        self.listed.push(component);
        let successors = std::mem::take(&mut self.successors[index]);
        for target in &successors {
            self.waiting[*target] -= 1;
            if self.waiting[*target] == 0 {
                self.ready.insert((self.least(*target)?, *target));
            }
        }
        self.successors[index] = successors;
        Ok(())
    }
}

/// A refining component written but for its `sub` list.
struct Refining {
    index: usize,
    states: Vec<ProductStateRef>,
    constraints: Vec<u32>,
    visibility: bool,
}

impl Refining {
    fn with_sub(self, sub: Vec<Component>) -> Component {
        let witness = if self.visibility {
            ComponentWitness::UnfairVisibility {
                constraints: self.constraints,
                sub,
            }
        } else {
            ComponentWitness::UnfairStrong {
                constraints: self.constraints,
                sub,
            }
        };
        Component {
            states: self.states,
            witness,
        }
    }
}

/// What [`written`] made of one analysis.
enum Written<'a> {
    Done(Component),
    /// A refining component, and the analyses of its refinement still to
    /// write as its `sub` list.
    Refines(Refining, &'a [Analysis]),
}

/// `analysis`, at `index` in its list, as a component: its states ascending
/// and its witness, or for a refining one everything but its `sub` list.
fn written<'a>(
    analysis: &'a Analysis,
    index: usize,
    refs: &Refs,
) -> Result<Written<'a>, ModelCheckRefusal> {
    let mut states = analysis
        .vertices()
        .iter()
        .map(|vertex| {
            refs.get(vertex.index())
                .cloned()
                .ok_or_else(|| fault("a-component-state-is-a-product-state"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    states.sort();
    let narrowed = |at: usize| u32::try_from(at).map_err(|_| fault("an-index-fits-u32"));
    let witness = match analysis.outcome() {
        Found::Trivial => ComponentWitness::Trivial,
        Found::MissingAcceptance { set } => ComponentWitness::MissingAcceptance {
            set: narrowed(*set)?,
        },
        Found::UnfairWeak { constraint } => ComponentWitness::UnfairWeak {
            constraint: narrowed(*constraint)?,
        },
        Found::UnfairVisibility { constraints, sub } | Found::UnfairStrong { constraints, sub } => {
            let refining = Refining {
                index,
                states,
                constraints: constraints
                    .iter()
                    .map(|at| narrowed(*at))
                    .collect::<Result<_, _>>()?,
                visibility: matches!(analysis.outcome(), Found::UnfairVisibility { .. }),
            };
            return Ok(Written::Refines(refining, sub));
        }
        Found::Fair => return Err(fault("a-proved-run-has-no-fair-component")),
    };
    Ok(Written::Done(Component { states, witness }))
}

/// The transitions of a proof's graphs.
struct Universe<S: LiveSubject> {
    /// Ascending by canonical bytes.
    transitions: Vec<Tr<S>>,
    identities: BTreeMap<Vec<u8>, Identity>,
}

#[cfg(test)]
mod tests {
    /// QSL-4271 FND-014: a cancel during the certified run's instance
    /// translation stops the run. No owning AC.
    #[test]
    fn a_cancel_during_instance_translation_stops_the_certified_run() {
        let cancelled = ItemRefusal::Automaton(fsl_eval::automaton::AutomatonError::Cancelled(
            CancelCause::Requested,
        ));
        assert!(matches!(
            certified_instances(Err(cancelled)),
            Ok(Err(CancelCause::Requested))
        ));
    }

    use fsl_eval::automaton::AutomatonStateKey;
    use fsl_eval::fairness::Graph;
    use ix_trace_rs::trace;

    use super::*;

    /// The recursive writer [`listed`] replaces, kept as the oracle it is
    /// compared with.
    fn listed_recursive<G: GraphView>(
        graph: &G,
        analyses: &[Analysis],
        refs: &Refs,
    ) -> Result<Vec<Component>, ModelCheckRefusal> {
        let scope: BTreeSet<Vertex> = analyses
            .iter()
            .flat_map(|analysis| analysis.vertices().iter().copied())
            .collect();
        let removed = analyses.first().map(Analysis::removed);
        let mut owner: BTreeMap<Vertex, usize> = BTreeMap::new();
        for (index, analysis) in analyses.iter().enumerate() {
            for vertex in analysis.vertices() {
                owner.insert(*vertex, index);
            }
        }
        let mut successors: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); analyses.len()];
        let mut waiting = vec![0_usize; analyses.len()];
        if let Some(removed) = removed {
            for (index, analysis) in analyses.iter().enumerate() {
                for vertex in analysis.vertices() {
                    for edge in graph.edges_from(*vertex) {
                        let Some(target) = owner.get(&edge.target).copied() else {
                            continue;
                        };
                        if target != index
                            && scope.contains(&edge.target)
                            && is_live(&edge, removed)
                            && successors[index].insert(target)
                        {
                            waiting[target] += 1;
                        }
                    }
                }
            }
        }
        let mut ready: BTreeSet<(Vertex, usize)> = BTreeSet::new();
        let least = |index: usize| analyses[index].vertices().iter().min().copied();
        for (index, count) in waiting.iter().enumerate() {
            if *count == 0 {
                ready.insert((
                    least(index).ok_or_else(|| fault("a-component-has-a-vertex"))?,
                    index,
                ));
            }
        }
        let mut listed = Vec::with_capacity(analyses.len());
        while let Some((_, index)) = ready.pop_first() {
            listed.push(component_recursive(graph, &analyses[index], refs)?);
            for target in &successors[index] {
                waiting[*target] -= 1;
                if waiting[*target] == 0 {
                    ready.insert((
                        least(*target).ok_or_else(|| fault("a-component-has-a-vertex"))?,
                        *target,
                    ));
                }
            }
        }
        if listed.len() != analyses.len() {
            return Err(fault("the-components-of-a-graph-are-acyclic"));
        }
        Ok(listed)
    }

    fn component_recursive<G: GraphView>(
        graph: &G,
        analysis: &Analysis,
        refs: &Refs,
    ) -> Result<Component, ModelCheckRefusal> {
        let mut states = analysis
            .vertices()
            .iter()
            .map(|vertex| {
                refs.get(vertex.index())
                    .cloned()
                    .ok_or_else(|| fault("a-component-state-is-a-product-state"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        states.sort();
        let index = |at: usize| u32::try_from(at).map_err(|_| fault("an-index-fits-u32"));
        let witness = match analysis.outcome() {
            Found::Trivial => ComponentWitness::Trivial,
            Found::MissingAcceptance { set } => {
                ComponentWitness::MissingAcceptance { set: index(*set)? }
            }
            Found::UnfairWeak { constraint } => ComponentWitness::UnfairWeak {
                constraint: index(*constraint)?,
            },
            Found::UnfairVisibility { constraints, sub } => ComponentWitness::UnfairVisibility {
                constraints: constraints
                    .iter()
                    .map(|at| index(*at))
                    .collect::<Result<_, _>>()?,
                sub: listed_recursive(graph, sub, refs)?,
            },
            Found::UnfairStrong { constraints, sub } => ComponentWitness::UnfairStrong {
                constraints: constraints
                    .iter()
                    .map(|at| index(*at))
                    .collect::<Result<_, _>>()?,
                sub: listed_recursive(graph, sub, refs)?,
            },
            Found::Fair => return Err(fault("a-proved-run-has-no-fair-component")),
        };
        Ok(Component { states, witness })
    }

    fn identity(index: usize) -> Identity {
        Identity::new(u64::try_from(index).expect("fits"))
    }

    /// One product state reference per vertex, distinct by index.
    fn refs(count: usize) -> Refs {
        (0..count)
            .map(|index| ProductStateRef {
                model_state: StateKey::from_canonical_bytes(index.to_be_bytes().to_vec()),
                automaton_state: AutomatonStateKey::imported(b"{}".to_vec()),
            })
            .collect()
    }

    fn written_text(written: Result<Vec<Component>, ModelCheckRefusal>) -> String {
        format!("{written:?}")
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

    /// The heap-stack writer equals the recursive one on the witness trees
    /// of random graphs: the same components in the same order, nested the
    /// same way, and the same refusal where a state reference is missing or
    /// a component is fair.
    #[trace("FR-126-AC-18", "TC-902")]
    #[test]
    fn the_listing_matches_the_recursive_listing() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut refining = 0;
        let mut refused = 0;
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
                let label = if rng.below(6) == 0 {
                    EdgeLabel::Stutter
                } else {
                    EdgeLabel::Transition(identity(rng.below(identities)))
                };
                graph
                    .add_edge(from, to, label)
                    .expect("both vertices exist");
            }
            if rng.below(3) == 0 {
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
            let analyses = analyze(&graph, &all, &constraints, &filament_exact::Cancel::new())
                .expect("a known vertex set is analysed");
            let refs = refs(if rng.below(8) == 0 {
                rng.below(count)
            } else {
                count
            });
            let expected = listed_recursive(&graph, &analyses, &refs);
            refining += usize::from(Analysis::steps(&analyses).count() > 2 * analyses.len());
            refused += usize::from(expected.is_err());
            assert_eq!(
                written_text(listed(&graph, &analyses, &refs)),
                written_text(expected)
            );
        }
        assert!(
            refining > 100,
            "the generator refines components: {refining}"
        );
        assert!(refused > 100, "the generator exercises refusals: {refused}");
    }

    /// Refinement levels of the deep input. Each level of the fairness
    /// filter rereads the whole remaining component against every
    /// constraint, so building the witness tree costs on the order of
    /// `LEVELS^3` reads; 2,000 levels are far past what the recursive writer
    /// fits in 512 KiB and still a few seconds of filter work.
    const LEVELS: usize = 2_000;

    /// Vertices `0..=levels` on a chain with an edge each way between
    /// neighbours; strong constraint `k` is enabled at vertex `k` and taken
    /// only by the edge into it, so the filter refines one vertex away per
    /// level and the witness tree is `levels` deep.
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
        let constraints = (0..levels)
            .map(|index| Constraint::strong([identity(index)]))
            .collect();
        (graph, constraints)
    }

    /// A witness tree `LEVELS` deep is written as nested components on a
    /// 512 KiB stack: level `k` lists the states from `k` on and is unfair
    /// on constraint `k`, and the last is trivial. The tree is read by
    /// reference and then dropped whole, through `ComponentWitness`'s
    /// iterative drop.
    #[trace("FR-126-AC-18", "TC-902")]
    #[test]
    fn a_deep_refinement_is_listed_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let (graph, constraints) = refining_chain(LEVELS);
                let all: BTreeSet<Vertex> = graph.vertices().collect();
                let analyses = analyze(&graph, &all, &constraints, &filament_exact::Cancel::new())
                    .expect("the chain is analysed");
                let refs = refs(LEVELS + 1);
                let tree = listed(&graph, &analyses, &refs).expect("the tree is listed");
                let mut pending: Vec<_> = tree.iter().collect();
                let mut level = 0;
                let mut trivial = 0;
                while let Some(component) = pending.pop() {
                    match &component.witness {
                        ComponentWitness::UnfairStrong { constraints, sub } => {
                            assert_eq!(constraints, &[u32::try_from(level).expect("fits")]);
                            assert_eq!(component.states.len(), LEVELS + 1 - level);
                            assert_eq!(sub.len(), 1);
                            pending.extend(sub.iter());
                            level += 1;
                        }
                        ComponentWitness::Trivial => trivial += 1,
                        other => panic!("unexpected witness at level {level}: {other:?}"),
                    }
                }
                assert_eq!((level, trivial), (LEVELS, 1));
                drop(tree);
            })
            .expect("the thread starts")
            .join()
            .expect("no overflow or panic on a 512 KiB stack");
    }
}
