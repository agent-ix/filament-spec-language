// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tests execute the graph/product APIs; they do not certify temporal formulas.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::model_check::{
    retain, Product, ProductFinding, ProductKey, ProductStateId, ProductTransition,
    PropertyComponent, RetainedGraph,
};
use fsl_analyze::model_check::{RetainedTransitionSystem, StateRebuildError};
use fsl_eval::simulation::{
    Expansion, ExpansionStop, ExplorationLimits, Footprint, Limit, Location, OfferedReductions,
    Outcome, TransitionSystem,
};
use ix_trace_rs::trace;

type Graph = RetainedGraph<usize, String, usize, usize>;

/// An in-memory implementation of the existing transition port. The edge
/// inventory is deliberately unsorted; all graph behavior is production code.
#[derive(Clone)]
struct Model {
    initial: Vec<usize>,
    edges: BTreeMap<usize, Vec<(String, usize)>>,
    stop: Option<usize>,
    expansions: Arc<AtomicUsize>,
}

impl Model {
    fn new(initial: &[usize], edges: &[(usize, &str, usize)]) -> Self {
        let mut result = Self {
            initial: initial.to_vec(),
            edges: BTreeMap::new(),
            stop: None,
            expansions: Arc::new(AtomicUsize::new(0)),
        };
        for &(source, transition, target) in edges {
            result
                .edges
                .entry(source)
                .or_default()
                .push((transition.to_owned(), target));
        }
        result
    }
}

const STOP: CatalogCode = CatalogCode::new("resource_exhausted", "insufficient-next-charge");

impl TransitionSystem for Model {
    type State = usize;
    type TransitionId = String;
    type Key = usize;
    type Finding = usize;

    type InitialError = std::convert::Infallible;

    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        self.initial.iter().cloned().map(Ok)
    }
    fn key(&self, state: &usize) -> usize {
        *state
    }
    fn successors(&self, state: &usize) -> Result<Expansion<String, usize, usize>, ExpansionStop> {
        self.expansions.fetch_add(1, Ordering::SeqCst);
        if self.stop == Some(*state) {
            return Err(ExpansionStop {
                allocation_requested: None,
                cause: STOP,
                limit: None,
            });
        }
        Ok(Expansion {
            successors: self.edges.get(state).cloned().unwrap_or_default(),
            findings: vec![*state],
        })
    }

    fn offered_reductions(&self) -> OfferedReductions {
        OfferedReductions {
            partial_order: true,
            ..OfferedReductions::NONE
        }
    }

    /// A transition writes the field that carries its name.
    fn footprint(&self, transition: &String) -> Option<Result<Footprint, ExpansionStop>> {
        let written = Location::AnyField {
            field: DeclarationKey {
                package: "toy".to_owned(),
                node: transition.clone(),
            },
        };
        Some(Ok(Footprint {
            writes: [written.clone()].into(),
            reads: [written].into(),
            ..Footprint::default()
        }))
    }
}

/// Reconstructing an expanded state reads retained metadata without invoking
/// the already-run successor callback again.
#[trace("FR-126-AC-32")]
#[test]
fn retained_state_reconstruction_does_not_repeat_successor_expansion() {
    let model = Model::new(&[0], &[(0, "next", 1), (1, "end", 2)]);
    let graph = run(&model);
    let expansions = model.expansions.load(Ordering::SeqCst);
    let restored = graph
        .state_at(&model, ProductStateId::from_index(2))
        .expect("the retained metadata restores the target state");
    assert_eq!(restored, 2);
    assert_eq!(model.expansions.load(Ordering::SeqCst), expansions);
}

impl RetainedTransitionSystem for Model {
    type Reconstruction = usize;

    fn reconstruction(&self, state: &usize) -> Result<usize, filament_canonical::Error> {
        Ok(*state)
    }

    fn restore(&self, reconstruction: &usize) -> Result<usize, StateRebuildError> {
        Ok(*reconstruction)
    }
}

fn run(model: &Model) -> Graph {
    let result = retain(
        model,
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap();
    assert!(matches!(result.outcome, Outcome::Exhaustive(_)));
    result.graph
}

fn retained(graph: &Graph, _model: &Model, id: ProductStateId) -> usize {
    serde_json::from_slice(
        graph
            .state(id)
            .expect("graph retains the key")
            .key
            .as_deref()
            .expect("exact graph retains canonical key bytes"),
    )
    .expect("usize key is JSON encoded")
}

fn edges<'a>(graph: &'a Graph, model: &Model) -> Vec<(usize, &'a str, usize)> {
    graph
        .edges()
        .iter()
        .map(|edge| {
            (
                retained(graph, model, edge.source),
                graph
                    .transition(edge)
                    .expect("every retained edge names an interned transition")
                    .as_str(),
                retained(graph, model, edge.target),
            )
        })
        .collect()
}

fn partitions(graph: &Graph, model: &Model) -> Vec<(Vec<usize>, bool)> {
    graph
        .components()
        .into_iter()
        .map(|component| {
            (
                component
                    .states
                    .into_iter()
                    .map(|id| retained(graph, model, id))
                    .collect(),
                component.cyclic,
            )
        })
        .collect()
}

/// Retention is only the unreduced part of FR-162-AC-2.
#[trace("TC-587", "FR-162-AC-2")]
#[trace("TC-453", "FR-101-AC-1", "FR-101-AC-9")]
#[test]
fn coalescing_retains_incoming_back_self_parallel_and_repeated_edges() {
    let model = Model::new(
        &[8, 0, 0],
        &[
            (0, "z", 2),
            (0, "a", 1),
            (0, "a", 1),
            (0, "b", 1),
            (1, "merge", 2),
            (2, "back", 0),
            (2, "self", 2),
        ],
    );
    let graph = run(&model);
    assert_eq!(
        graph
            .states()
            .iter()
            .enumerate()
            .map(|(index, _)| retained(&graph, &model, ProductStateId::from_index(index)))
            .collect::<Vec<_>>(),
        [0, 8, 1, 2]
    );
    assert_eq!(
        edges(&graph, &model),
        [
            (0, "a", 1),
            (0, "a", 1),
            (0, "b", 1),
            (0, "z", 2),
            (1, "merge", 2),
            (2, "back", 0),
            (2, "self", 2)
        ]
    );
    assert_eq!(graph.initial().len(), 2);
    assert_eq!(graph.transitions().len(), 6);
    assert_eq!(graph.edges()[0].transition, graph.edges()[1].transition);
    assert_ne!(graph.edges()[0].transition, graph.edges()[2].transition);
    for edge in graph.edges() {
        assert!(graph.permutation(edge).is_identity());
    }
    for (index, state) in graph.states().iter().enumerate() {
        assert!(state.expanded);
        assert!(state.state.is_none(), "expanded payloads are released");
        assert_eq!(
            state.findings,
            [retained(&graph, &model, ProductStateId::from_index(index))]
        );
        let id = graph
            .initial()
            .iter()
            .chain(graph.edges().iter().map(|edge| &edge.target))
            .find(|id| id.index() == index)
            .unwrap();
        assert_eq!(
            graph.outgoing(*id).count(),
            graph
                .edges()
                .iter()
                .filter(|edge| edge.source == *id)
                .count()
        );
    }
}

/// EN-1 SCC support, not the whole temporal example in this criterion.
#[test]
fn components_include_disconnected_cycles_self_loops_parallel_edges_and_isolates() {
    let model = Model::new(
        &[9, 0, 6],
        &[
            (0, "a", 1),
            (1, "a", 0),
            (1, "out", 2),
            (2, "a", 3),
            (2, "parallel", 3),
            (3, "a", 2),
            (3, "out", 4),
            (4, "self", 4),
            (6, "a", 7),
            (7, "a", 6),
        ],
    );
    let graph = run(&model);
    assert_eq!(
        partitions(&graph, &model),
        [
            (vec![0, 1], true),
            (vec![6, 7], true),
            (vec![9], false),
            (vec![2, 3], true),
            (vec![4], true)
        ]
    );
    assert_eq!(graph.edges().len(), 10);
}

/// Detects recursion on a production path, not a separate SCC prototype.
#[test]
fn a_deep_chain_and_cycle_decompose_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut model = Model::new(&[0], &[]);
            for source in 0..30_000 {
                model
                    .edges
                    .insert(source, vec![("next".to_owned(), source + 1)]);
            }
            let chain = run(&model);
            let parts = partitions(&chain, &model);
            assert_eq!(parts.len(), 30_001);
            assert!(parts
                .iter()
                .enumerate()
                .all(|(index, (members, cyclic))| members == &[index] && !cyclic));
            model.edges.insert(30_000, vec![("back".to_owned(), 0)]);
            let cycle = run(&model);
            assert_eq!(
                partitions(&cycle, &model),
                [((0..=30_000).collect::<Vec<_>>(), true)]
            );
            assert_eq!(cycle.edges().len(), 30_001);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[trace("TC-453", "FR-101-AC-1")]
#[test]
fn canonical_order_is_independent_of_port_inventory_order() {
    let model = Model::new(
        &[2, 0],
        &[(0, "same", 9), (0, "same", 3), (0, "a", 8), (3, "back", 0)],
    );
    let first = run(&model);
    assert_eq!(
        edges(&first, &model),
        [(0, "a", 8), (0, "same", 3), (0, "same", 9), (3, "back", 0)]
    );
    let mut reordered = model;
    reordered.initial.reverse();
    for successors in reordered.edges.values_mut() {
        successors.reverse();
    }
    assert_eq!(first, run(&reordered));
}

#[trace("TC-455", "FR-101-AC-7")]
#[test]
fn inclusive_caps_complete_exact_graphs_and_preserve_partial_edges() {
    let model = Model::new(&[0], &[(0, "next", 1), (1, "back", 0), (1, "self", 1)]);
    let limits = ExplorationLimits {
        max_states: 2,
        max_transitions: 3,
    };
    let exact = retain(&model, limits, IdentityLimits::default(), None, || false).unwrap();
    assert!(
        matches!(exact.outcome, Outcome::Exhaustive(stats) if stats.states == 2 && stats.transitions == 3 && stats.depth == 1)
    );
    let edge_cap = retain(
        &model,
        limits.with_max_transitions(2),
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap();
    assert!(matches!(
        edge_cap.outcome,
        Outcome::Bounded {
            limit: Limit::Transitions(2),
            ..
        }
    ));
    assert_eq!(
        edges(&edge_cap.graph, &model),
        [(0, "next", 1), (1, "back", 0)]
    );
    assert!(!edge_cap.graph.states()[1].expanded);
    assert!(edge_cap.graph.states()[1].findings.is_empty());
    let state_cap = retain(
        &model,
        limits.with_max_states(1),
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap();
    assert!(
        matches!(state_cap.outcome, Outcome::Bounded { stats, limit: Limit::States(1), ref frontier } if stats.states == 1 && stats.transitions == 1 && frontier.len() == 2)
    );
    assert!(state_cap.graph.edges().is_empty());
}

#[trace("TC-455", "FR-101-AC-7")]
#[test]
fn horizon_retains_closing_edges_from_states_below_the_bound() {
    let model = Model::new(&[0], &[(0, "next", 1), (1, "back", 0), (1, "next", 2)]);
    let result = retain(
        &model,
        ExplorationLimits::default(),
        IdentityLimits::default(),
        Some(2),
        || false,
    )
    .unwrap();
    assert!(
        matches!(result.outcome, Outcome::BoundReached { depth: 2, ref frontier, .. } if frontier.len() == 1)
    );
    assert_eq!(
        edges(&result.graph, &model),
        [(0, "next", 1), (1, "back", 0), (1, "next", 2)]
    );
    assert_eq!(
        partitions(&result.graph, &model),
        [(vec![0, 1], true), (vec![2], false)]
    );
    assert!(!result.graph.states()[2].expanded);
    let zero = retain(
        &model,
        ExplorationLimits::default(),
        IdentityLimits::default(),
        Some(0),
        || false,
    )
    .unwrap();
    assert!(matches!(
        zero.outcome,
        Outcome::BoundReached { depth: 0, .. }
    ));
    assert!(zero.graph.edges().is_empty());
}

#[trace("TC-453", "FR-101-AC-9")]
#[test]
fn initial_caps_and_empty_initial_set_are_explicit() {
    let model = Model::new(&[2, 0, 0, 1], &[]);
    for cap in [0, 2] {
        let result = retain(
            &model,
            ExplorationLimits::default().with_max_states(cap),
            IdentityLimits::default(),
            None,
            || false,
        )
        .unwrap();
        assert_eq!(result.graph.states().len(), cap);
        assert!(
            matches!(result.outcome, Outcome::Bounded { ref frontier, limit: Limit::States(value), .. } if value == cap && frontier.len() == 3)
        );
    }
    let empty = retain(
        &Model::new(&[], &[]),
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap();
    assert!(
        matches!(empty.outcome, Outcome::Exhaustive(stats) if stats.states == 0 && stats.transitions == 0 && stats.depth == 0)
    );
    assert!(empty.graph.components().is_empty());
}

#[trace("TC-455", "FR-101-AC-6")]
#[trace("TC-474", "FR-101-AC-12", "FR-101-AC-13")]
#[test]
fn cancellation_and_model_stops_preserve_frontier_and_findings() {
    let mut model = Model::new(&[0], &[(0, "a", 1), (0, "b", 2)]);
    model.stop = Some(1);
    let stopped = retain(
        &model,
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap();
    let expected: Vec<_> = stopped.graph.states()[1..]
        .iter()
        .map(|state| {
            fsl_eval::simulation::StateKey::from_canonical_bytes(
                state
                    .key
                    .as_ref()
                    .expect("exact graph retains keys")
                    .clone(),
            )
        })
        .collect();
    assert!(
        matches!(stopped.outcome, Outcome::Stopped { cause, ref frontier, .. } if cause == STOP && frontier == &expected)
    );
    assert_eq!(stopped.graph.states()[0].findings, [0]);
    assert!(stopped.graph.states()[1].findings.is_empty());
    let cancelled = retain(
        &model,
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || true,
    )
    .unwrap();
    assert!(
        matches!(cancelled.outcome, Outcome::Cancelled { stats, ref frontier, .. } if stats.transitions == 0 && frontier.len() == 1)
    );
    assert!(cancelled.graph.states()[0].findings.is_empty());
}

/// A genuine nondeterministic property-state component: q0 keeps searching,
/// q1 commits to seeing only letters whose second counter is not 2. This is
/// the supplied automaton from ADR-018 §6, not a formula translator/evaluator.
struct Property {
    stop: bool,
}

impl PropertyComponent<Model> for Property {
    type State = u8;
    type Key = u8;
    type Finding = &'static str;
    fn initial(&self, model: &usize) -> impl Iterator<Item = u8> + use<> {
        (model % 3 != 2).then_some(1).into_iter().chain([0])
    }
    fn key(&self, state: &u8) -> u8 {
        *state
    }
    fn advance(
        &self,
        state: &u8,
        _source: &usize,
        _transition: &ProductTransition<String>,
        target: &usize,
    ) -> Result<Vec<u8>, ExpansionStop> {
        if self.stop {
            return Err(ExpansionStop {
                allocation_requested: None,
                cause: STOP,
                limit: None,
            });
        }
        Ok(match (*state, target % 3 == 2) {
            (0, false) => vec![1, 0],
            (0, true) => vec![0],
            (_, false) => vec![1],
            (_, true) => vec![],
        })
    }
    fn findings(&self, state: &u8, _model: &usize) -> Result<Vec<&'static str>, ExpansionStop> {
        Ok(if *state == 1 {
            vec!["committed"]
        } else {
            vec![]
        })
    }
    fn close(&self, state: &u8, _model: &usize) -> Result<Vec<&'static str>, ExpansionStop> {
        Ok(if *state == 1 {
            vec!["closed-unmet"]
        } else {
            vec!["closed-search"]
        })
    }
}

fn counters() -> Model {
    let mut model = Model::new(&[0], &[]);
    for x in 0..3 {
        for y in 0..3 {
            model.edges.insert(
                x * 3 + y,
                vec![
                    ("b".to_owned(), x * 3 + (y + 1) % 3),
                    ("a".to_owned(), ((x + 1) % 3) * 3 + y),
                ],
            );
        }
    }
    model
}

/// FR-162-AC-2's footprint half: the product offers the partial-order
/// reduction its model component offers and nothing else, a model
/// transition has its model component's footprint, and the terminal stutter
/// edge has an empty one, so no ample-set candidate holds it.
#[trace("TC-587", "FR-162-AC-2")]
#[test]
fn product_delegates_the_footprint_hook_and_the_stutter_edge_has_none() {
    let model = counters();
    let property = Property { stop: false };
    let product = Product::infinite(&model, &property);
    assert_eq!(
        product.offered_reductions(),
        OfferedReductions {
            partial_order: true,
            ..OfferedReductions::NONE
        }
    );
    for name in ["a", "b"] {
        let transition = name.to_owned();
        assert_eq!(
            product.footprint(&ProductTransition::Model(transition.clone())),
            model.footprint(&transition),
        );
        assert!(matches!(
            product.footprint(&ProductTransition::Model(transition)),
            Some(Ok(footprint)) if !footprint.writes.is_empty()
        ));
    }
    assert_eq!(
        product.footprint(&ProductTransition::TerminalStutter),
        Some(Ok(Footprint::default()))
    );
}

#[trace("TC-587", "FR-162-AC-2")]
#[test]
fn product_preserves_distinct_property_states_and_all_model_edges() {
    let model = counters();
    let property = Property { stop: false };
    let product = Product::infinite(&model, &property);
    let result = retain(
        &product,
        ExplorationLimits {
            max_states: 15,
            max_transitions: 39,
        },
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap();
    let graph = &result.graph;
    assert!(
        matches!(result.outcome, Outcome::Exhaustive(stats) if stats.states == 15 && stats.transitions == 39)
    );
    let pairs: BTreeSet<_> = graph
        .states()
        .iter()
        .enumerate()
        .map(|(index, _)| {
            let state = graph
                .state_at(&product, ProductStateId::from_index(index))
                .expect("the product path replays");
            (state.model, state.property)
        })
        .collect();
    let expected: BTreeSet<_> = (0..9)
        .flat_map(|model| {
            if model % 3 == 2 {
                vec![(model, 0)]
            } else {
                vec![(model, 0), (model, 1)]
            }
        })
        .collect();
    assert_eq!(pairs, expected);
    assert_eq!(graph.initial().len(), 2);
    let mut actual_edges = BTreeMap::new();
    for edge in graph.edges() {
        let source = graph
            .state_at(&product, edge.source)
            .expect("source replays");
        let target = graph
            .state_at(&product, edge.target)
            .expect("target replays");
        let ProductTransition::Model(identity) = graph.transition(edge).expect("transition id")
        else {
            panic!("no terminal state in the counters");
        };
        *actual_edges
            .entry((
                (source.model, source.property),
                identity.clone(),
                (target.model, target.property),
            ))
            .or_insert(0) += 1;
        assert!(graph.permutation(edge).is_identity());
    }
    // Independently authored transition relation for the supplied automaton.
    let mut expected_edges = BTreeMap::new();
    for &(m, q) in &expected {
        let x = m / 3;
        let y = m % 3;
        for (identity, target) in [("a", ((x + 1) % 3) * 3 + y), ("b", x * 3 + (y + 1) % 3)] {
            if q == 0 {
                expected_edges.insert(((m, q), identity.to_owned(), (target, 0)), 1);
            }
            if target % 3 != 2 {
                expected_edges.insert(((m, q), identity.to_owned(), (target, 1)), 1);
            }
        }
    }
    assert_eq!(actual_edges, expected_edges);
    let mut components: Vec<_> = graph
        .components()
        .into_iter()
        .map(|component| {
            let mut members: Vec<_> = component
                .states
                .into_iter()
                .map(|id| {
                    let state = graph
                        .state_at(&product, id)
                        .expect("component state replays");
                    (state.model, state.property)
                })
                .collect();
            members.sort_unstable();
            assert!(component.cyclic);
            members
        })
        .collect();
    components.sort();
    let mut expected_components = vec![
        (0..9).map(|m| (m, 0)).collect::<Vec<_>>(),
        vec![(0, 1), (3, 1), (6, 1)],
        vec![(1, 1), (4, 1), (7, 1)],
    ];
    expected_components.sort();
    assert_eq!(components, expected_components);
    assert_eq!(
        result,
        retain(
            &product,
            ExplorationLimits::default(),
            IdentityLimits::default(),
            None,
            || false
        )
        .unwrap()
    );
}

#[test]
fn bounded_terminal_closes_while_infinite_terminal_advances_property() {
    let model = Model::new(&[0], &[]);
    let property = Property { stop: false };
    let bounded = retain(
        &Product::bounded(&model, &property),
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap();
    assert!(bounded.graph.edges().is_empty());
    assert_eq!(bounded.graph.states().len(), 2);
    assert_eq!(
        bounded.graph.states()[1].findings,
        [
            ProductFinding::Model(0),
            ProductFinding::Property("committed"),
            ProductFinding::Property("closed-unmet")
        ]
    );
    assert!(bounded
        .graph
        .components()
        .iter()
        .all(|component| !component.cyclic));
    let infinite_product = Product::infinite(&model, &property);
    let infinite = retain(
        &infinite_product,
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap();
    assert_eq!(infinite.graph.edges().len(), 3);
    assert!(infinite.graph.edges().iter().all(|edge| {
        infinite.graph.transition(edge) == Some(&ProductTransition::TerminalStutter)
    }));
    let moves: BTreeSet<_> = infinite
        .graph
        .edges()
        .iter()
        .map(|edge| {
            let source = infinite
                .graph
                .state_at(&infinite_product, edge.source)
                .expect("source replays");
            let target = infinite
                .graph
                .state_at(&infinite_product, edge.target)
                .expect("target replays");
            (source.property, target.property)
        })
        .collect();
    assert_eq!(moves, BTreeSet::from([(0, 0), (0, 1), (1, 1)]));
    assert!(infinite
        .graph
        .components()
        .iter()
        .all(|component| component.cyclic));
    assert!(!infinite
        .graph
        .states()
        .iter()
        .flat_map(|state| &state.findings)
        .any(|finding| matches!(
            finding,
            ProductFinding::Property("closed-unmet" | "closed-search")
        )));
}

#[trace("TC-453", "FR-101-AC-2")]
#[test]
fn product_keys_are_unambiguous_and_stutter_cannot_alias_model_identity() {
    let key = |model: &str, property: &str| {
        filament_canonical::to_vec(
            &ProductKey {
                model: model.to_owned(),
                property: property.to_owned(),
            },
            filament_canonical::Limits::new(100),
        )
        .unwrap()
    };
    assert_eq!(key("ab", "c"), br#"["ab","c"]"#);
    assert_ne!(key("ab", "c"), key("a", "bc"));
    assert_ne!(key("a", "q0"), key("a", "q1"));
    let encode_step =
        |step| filament_canonical::to_vec(&step, filament_canonical::Limits::new(100)).unwrap();
    assert_ne!(
        encode_step(ProductTransition::Model("terminal-stutter".to_owned())),
        encode_step(ProductTransition::<String>::TerminalStutter)
    );
}

#[trace("TC-474", "FR-101-AC-12")]
#[test]
fn property_stops_propagate_without_retaining_a_partial_product_expansion() {
    let model = Model::new(&[0], &[(0, "a", 1)]);
    let property = Property { stop: true };
    let result = retain(
        &Product::infinite(&model, &property),
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap();
    assert!(
        matches!(result.outcome, Outcome::Stopped { cause, ref frontier, .. } if cause == STOP && frontier.len() == 2)
    );
    assert!(result.graph.edges().is_empty());
    assert!(result
        .graph
        .states()
        .iter()
        .all(|state| !state.expanded && state.findings.is_empty()));
}

#[trace("TC-453", "FR-101-AC-11")]
#[test]
fn canonical_encoding_failures_are_typed_errors() {
    let model = Model::new(&[0], &[(0, "identity-too-large", 1)]);
    let error = retain(
        &model,
        ExplorationLimits::default(),
        IdentityLimits::default().with_input_bytes(2),
        None,
        || false,
    )
    .unwrap_err();
    assert!(matches!(
        error,
        fsl_analyze::model_check::RetainError::Encoding(filament_canonical::Error::Limit(_))
    ));
    let invalid = Model::new(&[usize::MAX], &[]);
    assert!(retain(
        &invalid,
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false
    )
    .is_err());
}

/// An independent transitive-closure oracle covers every three-node directed
/// graph, including edges into a previously finished component.
#[test]
fn component_partition_agrees_with_mutual_reachability_on_all_three_node_graphs() {
    for mask in 0u16..512 {
        let mut model = Model::new(&[0, 1, 2], &[]);
        let mut reachable = [[false; 3]; 3];
        for (source, row) in reachable.iter_mut().enumerate() {
            for (target, cell) in row.iter_mut().enumerate() {
                *cell = mask & (1 << (source * 3 + target)) != 0;
                if *cell {
                    model
                        .edges
                        .entry(source)
                        .or_default()
                        .push(("edge".to_owned(), target));
                }
            }
            row[source] = true;
        }
        for via in 0..3 {
            for source in 0..3 {
                for target in 0..3 {
                    reachable[source][target] |= reachable[source][via] && reachable[via][target];
                }
            }
        }
        let graph = run(&model);
        let components = graph.components();
        for (source, row) in reachable.iter().enumerate() {
            for (target, &forward) in row.iter().enumerate() {
                let same_component = components.iter().any(|component| {
                    component
                        .states
                        .iter()
                        .any(|id| retained(&graph, &model, *id) == source)
                        && component
                            .states
                            .iter()
                            .any(|id| retained(&graph, &model, *id) == target)
                });
                assert_eq!(
                    same_component,
                    forward && reachable[target][source],
                    "mask={mask}, {source}->{target}"
                );
            }
        }
        for component in components {
            let source = retained(&graph, &model, component.states[0]);
            assert_eq!(
                component.cyclic,
                component.states.len() > 1 || mask & (1 << (source * 3 + source)) != 0,
                "mask={mask}"
            );
        }
        assert_eq!(
            graph.edges().len(),
            usize::try_from(mask.count_ones()).unwrap()
        );
    }
}

/// A property adapter tracks the actual step anchor as its own state.
struct AnchoredProperty;

impl PropertyComponent<Model> for AnchoredProperty {
    type State = String;
    type Key = String;
    type Finding = ();
    fn initial(&self, _model: &usize) -> impl Iterator<Item = String> + use<> {
        std::iter::once("initialization".to_owned())
    }
    fn key(&self, state: &String) -> String {
        state.clone()
    }
    fn advance(
        &self,
        _state: &String,
        _source: &usize,
        transition: &ProductTransition<String>,
        _target: &usize,
    ) -> Result<Vec<String>, ExpansionStop> {
        Ok(vec![match transition {
            ProductTransition::Model(identity) => identity.clone(),
            ProductTransition::TerminalStutter | ProductTransition::StutterClosure => {
                "stutter".to_owned()
            }
        }])
    }
    fn findings(&self, _state: &String, _model: &usize) -> Result<Vec<()>, ExpansionStop> {
        Ok(vec![])
    }
    fn close(&self, _state: &String, _model: &usize) -> Result<Vec<()>, ExpansionStop> {
        Ok(vec![])
    }
}

#[test]
fn model_step_anchors_reach_the_property_component_even_at_the_same_model_state() {
    let model = Model::new(&[0], &[(0, "b", 0), (0, "a", 0)]);
    let property = AnchoredProperty;
    let product = Product::infinite(&model, &property);
    let graph = retain(
        &product,
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false,
    )
    .unwrap()
    .graph;
    assert_eq!(
        graph
            .states()
            .iter()
            .enumerate()
            .map(|(index, _)| {
                let state = graph
                    .state_at(&product, ProductStateId::from_index(index))
                    .expect("the product path replays");
                (state.model, state.property)
            })
            .collect::<Vec<_>>(),
        [
            (0, "initialization".to_owned()),
            (0, "a".to_owned()),
            (0, "b".to_owned()),
        ]
    );
    assert_eq!(graph.edges().len(), 6);
    for edge in graph.edges() {
        let ProductTransition::Model(identity) = graph.transition(edge).expect("transition id")
        else {
            panic!("a model operation, not stutter");
        };
        assert_eq!(
            &graph
                .state_at(&product, edge.target)
                .expect("the product path replays")
                .property,
            identity
        );
    }
}
