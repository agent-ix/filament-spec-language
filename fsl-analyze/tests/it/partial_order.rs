// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-021 §7.2, §7.5 and FR-156-AC-3's ring (FR-156, FR-157, FR-162,
//! TC-576 to TC-579, TC-587, TC-617): partial-order reduction over
//! independent counters, a ring that would ignore a visible transition and
//! the `Gate` whose fairness class another operation enables.
//!
//! The ample sets are read from the model-level graph `retain_reduced`
//! builds under [`Por`] for the one instance a test names, so each state's
//! ample set is the operations of its retained edges. The verdicts and
//! product counts come from `check_model`, which runs every instance of the
//! claim.

use crate::route::TestRoot;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::FormulaNodeId as SourceFormulaNodeId;
use filament_exact::{EffectiveId, ObjectId, ObjectReference, OriginalDeclarationKey, UniverseId};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_analyze::model_check::{retain_reduced, Ample, Atoms, Choice, Por, ProductStateId};
use fsl_engine_kernel::model_check::graph::Reduction;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use fsl_eval::simulation::{
    ExpansionFailure, ExplorationLimits, Location, SymmetryClass, SymmetryGroup, TransitionSystem,
};
use fsl_replay::{
    settle_model_check, AppliedReduction, Certification, CounterexampleKind, IncompleteCause,
    InconclusiveCause, ModelCheckItem, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome,
    ModelTraceObservation, ProofBasis, ProofCertificate, Proviso, ReductionCause, ResultLabel,
    SettlementBasis, TerminalValue,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::FixtureCheckedCopy};
use fsl_route::reductions::{Reductions, SymmetryDeclaration};
use fsl_semantics::model::footprint::{FootprintObject, SymbolicLocation};
use ix_trace_rs::trace;

use crate::por_world::{self, gate, gate_state, gate_with, ring, ring_state, Fixture, Guard};
use crate::reduction_world::{
    atom, counters, start, value, values, Clause, Shape, World, INFINITE,
};

const KEYS: [&str; 3] = ["a", "b", "c"];

fn source_formula_nodes(nodes: &[FormulaNodeId]) -> Vec<SourceFormulaNodeId> {
    nodes
        .iter()
        .map(|node| SourceFormulaNodeId::from_arena_index(node.index()))
        .collect()
}

/// §7.2's `bump`: below 2, advance by one.
const BUMPS: &str = "pre Below using v on M::Counter::bump { self.v < 2 }\n\
     post Up using v on M::Counter::bump { self.v - pre(self.v) = 1 }\n";

/// ADR-021 §7.2's `ReachesTwo`.
pub(crate) const REACHES_TWO: &str = "eventually holds(x.v = 2)";

pub(crate) fn reduced() -> Reductions {
    Reductions {
        partial_order: true,
        ..Reductions::default()
    }
}

/// §7.2's subject: three counters over `Int[0, 2]`, all at 0, with `clauses`.
fn bumps(clauses: &[Clause<'_>]) -> World {
    let shape = Shape {
        symmetric: false,
        max: 2,
        link: false,
    };
    World::new(shape, BUMPS, clauses, &[start([0, 0, 0])], &KEYS)
}

fn reaches_two() -> World {
    bumps(&[Clause {
        profile: INFINITE,
        formula: REACHES_TWO,
    }])
}

#[trace("TC-576", "FR-156-AC-2")]
#[test]
fn ordered_discovery_uses_c2_fifo_for_an_applied_reduction() {
    use fsl_eval::simulation::model::{observe_product_boundaries, ProductRouteBoundary};
    use std::{cell::RefCell, rc::Rc};

    // A quantified safety claim observes every counter, making every bump
    // visible. Deadlock freedom leaves the independent bumps eligible for POR.
    let world = reaches_two();
    let boundaries = Rc::new(RefCell::new(Vec::new()));
    let observed = Rc::clone(&boundaries);
    let result = observe_product_boundaries(
        move |boundary| observed.borrow_mut().push(boundary),
        || {
            world.run(
                None,
                Vec::new(),
                reduced(),
                None,
                ModelCheckLimits::default(),
            )
        },
    )
    .expect("the reduced deadlock check completes");
    let ModelCheckOutcome::Violated { counterexample, .. } = result else {
        panic!("expected a concrete deadlock witness, got {result:?}");
    };
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    assert_eq!(counterexample.prefix.len(), 6);
    let positions = world.positions(&counterexample);
    assert_eq!(values(&positions[6]), (2, 2, 2));
    let moved: Vec<&str> = positions
        .windows(2)
        .map(|pair| {
            KEYS.into_iter()
                .find(|key| value(&pair[0], key) != value(&pair[1], key))
                .expect("a step changes its receiver")
        })
        .collect();
    assert_eq!(moved, ["a", "a", "b", "b", "c", "c"]);
    let boundaries = boundaries.borrow();
    assert!(boundaries.contains(&ProductRouteBoundary::OrderedParent(0)));
    assert!(boundaries.iter().any(|event| matches!(
        event,
        ProductRouteBoundary::ReductionPruned { before, after } if before > after
    )));
}

/// The chooser `retain_reduced` calls: the ample set of `por`, with a
/// transition fresh when every successor through it is undiscovered.
struct ModelAmple<'p, 'r, 'a>(&'p Por<'r, 'a>);

impl<'r, 'a> Ample<ModelSystem<'a>> for ModelAmple<'_, 'r, 'a> {
    fn choose(
        &self,
        state: &ModelSimState,
        _findings: &[ModelFinding],
        successors: &[(&ModelTransition, bool)],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Choice<ModelTransition>, ExpansionFailure> {
        let mut enabled: Vec<ModelTransition> = successors
            .iter()
            .map(|(transition, _)| (*transition).clone())
            .collect();
        enabled.sort();
        enabled.dedup();
        let fresh = |transition: &ModelTransition| {
            successors
                .iter()
                .filter(|(held, _)| *held == transition)
                .all(|(_, fresh)| *fresh)
        };
        let chosen = self.0.ample(state, &enabled, &fresh, ctx)?;
        Ok(if chosen.len() == enabled.len() {
            Choice::All
        } else {
            Choice::Only(chosen)
        })
    }
}

/// The operation a transition applies, by name.
fn operation_of(transition: &ModelTransition) -> String {
    let text = transition.operation();
    let node = text
        .split("\"node\":\"")
        .nth(1)
        .and_then(|rest| rest.split('"').next())
        .expect("a node");
    node.rsplit('/').next().expect("a name").to_owned()
}

/// The enabled transition of `state` that applies `operation`.
fn named(system: &ModelSystem<'_>, state: &ModelSimState, operation: &str) -> ModelTransition {
    system
        .successors(state, &mut TestRoot::new().exec())
        .expect("the state expands")
        .successors
        .into_iter()
        .map(|(transition, _)| transition)
        .find(|transition| operation_of(transition) == operation)
        .unwrap_or_else(|| panic!("{operation} is not enabled"))
}

/// Every state a reduced model-level search stores, in discovery order, each
/// with the label of every edge it retains, and the retained edge count.
fn ample_sets<'a, S: Clone>(
    system: &ModelSystem<'a>,
    por: &Por<'_, 'a>,
    summarise: impl Fn(&ModelSimState) -> S,
    label: impl Fn(&ModelSimState, &ModelSimState, &ModelTransition) -> String,
) -> (Vec<(S, Vec<String>)>, usize) {
    let root = TestRoot::new();
    let mut exec = root.exec();
    let exploration = retain_reduced(
        system,
        Reduction {
            group: &SymmetryGroup::default(),
            ample: Some(&ModelAmple(por)),
        },
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false,
        &mut exec,
    )
    .expect("the states encode");
    let graph = exploration.graph;
    let states = graph
        .states()
        .iter()
        .enumerate()
        .map(|(index, _state)| {
            let source_state = graph
                .state_at(
                    system,
                    graph.id_at(index).expect("retained graph issues ids"),
                    &exec,
                )
                .expect("retained metadata restores the source state");
            let operations = graph
                .edges()
                .iter()
                .filter(|edge| edge.source.index() == index)
                .map(|edge| {
                    let target = graph
                        .state_at(system, edge.target, &exec)
                        .expect("retained metadata restores the target state");
                    label(
                        &source_state,
                        &target,
                        graph
                            .transition(edge)
                            .expect("every retained edge names an interned transition"),
                    )
                })
                .collect();
            (summarise(&source_state), operations)
        })
        .collect();
    (states, graph.edges().len())
}

fn counters_por<'r, 'a>(
    world: &'r World,
    system: &'r ModelSystem<'a>,
    letters: &'r (crate::reduction_world::Letters, Vec<SourceFormulaNodeId>),
    instances: &'r [ModelInstance],
) -> Por<'r, 'a> {
    Por::new(
        system,
        Some(Atoms {
            letters: &letters.0,
            nodes: &letters.1,
            guarded: false,
        }),
        instances,
        world.clause(0).fairness(),
        None,
        &TestRoot::new().exec(),
    )
    .expect("the footprints derive")
}

/// The declaration key of `Counter.v`.
fn counter_field() -> filament_checked::key::DeclarationKey {
    filament_checked::key::DeclarationKey {
        package: "test/sym".to_owned(),
        node: "ix://test/sym/Counter/v".to_owned(),
    }
}

fn counter_instance(key: &str) -> [ModelInstance; 1] {
    [ModelInstance {
        population: counters(),
        key: key.to_owned(),
    }]
}

/// The values of the three counters.
type Counts = (i64, i64, i64);

/// The key of the counter an edge bumps.
fn bumped(source: &ModelSimState, target: &ModelSimState, _: &ModelTransition) -> String {
    KEYS.into_iter()
        .find(|key| value(source, key) != value(target, key))
        .expect("a bump changes its receiver")
        .to_owned()
}

/// FR-156-AC-1: for `x = a`, `bump(a)` is visible and `bump(b)` and
/// `bump(c)` are not. The ample sets are `{bump(b)}` at `(0,0,0)` and
/// `(0,1,0)`, `{bump(c)}` at `(0,2,0)` and `(0,2,1)`, `E(s)` at `(0,2,2)` and
/// `(1,2,2)`, and none at `(2,2,2)`: 7 model states and 6 model transitions
/// where the unreduced search stores 27. The run, which checks the three
/// instances, stores 6 product states for each of the three negations and
/// proves the claim under no certificate; the unreduced run stores 18 each
/// and holds with FR-339's component certificate.
#[trace("TC-576", "FR-156-AC-1")]
#[test]
fn ample_sets_reduce_independent_bumps_to_one_interleaving() {
    let world = reaches_two();
    let system = world.system();
    let (letters, provider_nodes) = world.letters(0, vec![atom(|v| Some(v == 2))]);
    let source_nodes = source_formula_nodes(&provider_nodes);
    let letters_with_nodes = (letters, source_nodes);
    let instances = counter_instance("a");
    let por = counters_por(&world, &system, &letters_with_nodes, &instances);

    // S3 derives the atom's read footprint with `over` symbolic: `x.v`.
    assert_eq!(
        letters_with_nodes
            .0
            .reads(provider_nodes[0], &TestRoot::new().exec())
            .expect("a footprint"),
        [SymbolicLocation::Field {
            object: FootprintObject::Receiver,
            field: counter_field(),
        }]
        .into()
    );
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let visible = |key: &str| {
        let transition = system
            .successors(&initial, &mut TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(_, state)| value(state, key) == 1)
            .expect("each counter bumps")
            .0;
        por.visible(&initial, &transition, &mut TestRoot::new().exec())
            .expect("visibility")
    };
    assert_eq!(
        (visible("a"), visible("b"), visible("c")),
        (true, false, false)
    );

    let (states, edges) = ample_sets(&system, &por, values, bumped);
    assert_eq!(edges, 6);
    let expected: [(Counts, &[&str]); 7] = [
        ((0, 0, 0), &["b"]),
        ((0, 1, 0), &["b"]),
        ((0, 2, 0), &["c"]),
        ((0, 2, 1), &["c"]),
        ((0, 2, 2), &["a"]),
        ((1, 2, 2), &["a"]),
        ((2, 2, 2), &[]),
    ];
    assert_eq!(
        states,
        expected
            .iter()
            .map(|(state, keys)| (*state, keys.iter().map(|key| (*key).to_owned()).collect()))
            .collect::<Vec<_>>()
    );

    let reduced = world
        .run(
            Some(0),
            vec![atom(|v| Some(v == 2))],
            reduced(),
            None,
            ModelCheckLimits::default(),
        )
        .expect("checks");
    let ModelCheckOutcome::HoldsReduced { reductions, stats } = reduced else {
        panic!("expected a reduced proof, got {reduced:?}");
    };
    assert_eq!(
        reductions,
        [AppliedReduction::PartialOrder {
            proviso: Proviso::BreadthFirstRevisit
        }]
    );
    assert_eq!(stats.product_states, 3 * 6);
    let unreduced = world
        .run(
            Some(0),
            vec![atom(|v| Some(v == 2))],
            Reductions::default(),
            None,
            ModelCheckLimits::default(),
        )
        .expect("checked");
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Component(_),
        stats,
    } = unreduced
    else {
        panic!("expected a component certificate, got {unreduced:?}");
    };
    assert_eq!(stats.product_states, 3 * 18);
}

/// FR-156-AC-2: for the deadlock-freedom item no transition is visible, the
/// reduced search reaches `(2,2,2)` and refutes with a six-step prefix, as the
/// unreduced search does.
#[trace("TC-576", "FR-156-AC-2")]
#[test]
fn the_deadlock_item_sees_no_visible_transition_and_reaches_the_terminal_state() {
    let world = reaches_two();
    let reduced = world
        .run(None, vec![], reduced(), None, ModelCheckLimits::default())
        .expect("checks");
    let ModelCheckOutcome::Violated {
        counterexample,
        stats,
    } = &reduced
    else {
        panic!("expected a deadlock, got {reduced:?}");
    };
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    assert_eq!(counterexample.prefix.len(), 6);
    let positions = world.positions(counterexample);
    assert_eq!(values(&positions[6]), (2, 2, 2));
    // With nothing visible the first singleton candidate in canonical order
    // is `bump(a)`: the path is `a, a, b, b, c, c`.
    let moved: Vec<&str> = positions
        .windows(2)
        .map(|pair| {
            KEYS.into_iter()
                .find(|key| value(&pair[0], key) != value(&pair[1], key))
                .expect("a step changes its receiver")
        })
        .collect();
    assert_eq!(moved, ["a", "a", "b", "b", "c", "c"]);
    // One interleaving: 7 states, 6 edges.
    assert_eq!((stats.product_states, stats.product_edges), (7, 6));
    let unreduced = world
        .run(
            None,
            vec![],
            Reductions::default(),
            None,
            ModelCheckLimits::default(),
        )
        .expect("checks");
    let ModelCheckOutcome::Violated {
        counterexample: plain,
        ..
    } = &unreduced
    else {
        panic!("expected a deadlock, got {unreduced:?}");
    };
    assert_eq!(plain.kind, CounterexampleKind::Deadlock);
    assert_eq!(plain.prefix.len(), 6);
    assert!(matches!(
        world.replay(counterexample.as_ref().fixture_copy()),
        ModelTraceObservation::Reproduced { .. }
    ));
}

// ---------------------------------------------------------------------------
// The Gate (ADR-021 §7.5, FR-157)
// ---------------------------------------------------------------------------

/// FR-157's claims: `Opens` under `fair weak go`, with no fairness, under
/// `fair weak each go` and under `fair strong go`.
pub(crate) const OPENS: [&str; 4] = [
    "fair weak M::Gate::go; eventually holds(x.done)",
    "eventually holds(x.done)",
    "fair weak each M::Gate::go; eventually holds(x.done)",
    "fair strong M::Gate::go; eventually holds(x.done)",
];

fn done() -> Vec<por_world::Atom> {
    vec![Box::new(|state, key| {
        por_world::truth(state, "gates", key, "Gate/done")
    })]
}

/// The Gate model's [`Por`] for the instance `g` of clause `clause`, over
/// `fixture`'s system, with `fairness` in place of the clause's when given.
struct GatePor<'f> {
    fixture: &'f Fixture,
    system: ModelSystem<'f>,
    letters: (por_world::Letters, Vec<SourceFormulaNodeId>),
    instances: [ModelInstance; 1],
}

impl<'f> GatePor<'f> {
    fn new(fixture: &'f Fixture, clause: usize) -> Self {
        let (letters, nodes) = fixture.letters(clause, done());
        Self {
            fixture,
            system: fixture.system(),
            letters: (letters, source_formula_nodes(&nodes)),
            instances: [ModelInstance {
                population: por_world::key("gates"),
                key: "g".to_owned(),
            }],
        }
    }

    fn por(&self, clause: usize) -> Por<'_, 'f> {
        Por::new(
            &self.system,
            Some(Atoms {
                letters: &self.letters.0,
                nodes: &self.letters.1,
                guarded: false,
            }),
            &self.instances,
            self.fixture.clause(clause).fairness(),
            None,
            &TestRoot::new().exec(),
        )
        .expect("the footprints derive")
    }
}

/// The operations of the transitions of `state` that are visible, by name.
fn visible_operations(
    por: &Por<'_, '_>,
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Vec<String> {
    let root = TestRoot::new();
    let mut exec = root.exec();
    let mut visible = Vec::new();
    for transition in system
        .transition_identities(state, &mut exec)
        .expect("identities")
    {
        if por
            .visible(state, &transition, &mut exec)
            .expect("visibility")
        {
            visible.push(operation_of(&transition));
        }
    }
    visible
}

fn labelled(_: &ModelSimState, _: &ModelSimState, transition: &ModelTransition) -> String {
    operation_of(transition)
}

/// FR-157-AC-1: under `fair weak go`, `arm` and `arm2` are visible (each
/// writes a location of `go(g)`'s enabling footprint and neither is in
/// `go`'s class), `go` is visible by the atom and `toggle` is not. The ample
/// set at `(F,F,F,F)` is `{toggle}`; at `(T,F,F,F)` the candidate `{toggle}`
/// reaches the discovered `(F,F,F,F)`, fails C3, and the state is fully
/// expanded. The reduced product keeps the cycle `(F,F,F,F)` and `(T,F,F,F)`,
/// where `go` is disabled, which passes the weak filter, and the run returns
/// the unreduced run's verdict and lasso: an empty stem and the loop
/// `toggle, toggle`.
#[trace("TC-578", "FR-157-AC-1")]
#[test]
fn fairness_visibility_keeps_the_fair_violation() {
    let fixture = gate(Guard::Pre, false, &OPENS);
    let holder = GatePor::new(&fixture, 0);
    let por = holder.por(0);
    let start = fixture.start();
    let mut visible = visible_operations(&por, &holder.system, &start);
    visible.sort();
    assert_eq!(visible, ["arm", "arm2", "go"]);

    let (states, _) = ample_sets(&holder.system, &por, gate_state, labelled);
    assert_eq!(
        states[0],
        ((false, false, false, false), vec!["toggle".to_owned()])
    );
    assert_eq!(
        states[1],
        (
            (true, false, false, false),
            vec!["arm".to_owned(), "toggle".to_owned()]
        )
    );

    let reduced_run = fixture.run(Some(0), done(), reduced()).expect("checks");
    let plain = fixture
        .run(Some(0), done(), Reductions::default())
        .expect("checks");
    for outcome in [&reduced_run, &plain] {
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("expected a violation, got {outcome:?}");
        };
        let lasso = counterexample.lasso.as_ref().expect("a lasso");
        assert_eq!(lasso.entry, 0, "an empty stem");
        let positions = fixture.positions(counterexample);
        assert_eq!(
            positions.iter().map(gate_state).collect::<Vec<_>>(),
            [
                (false, false, false, false),
                (true, false, false, false),
                (false, false, false, false)
            ]
        );
        assert!(matches!(
            fixture.replay(Some(0), counterexample.as_ref().fixture_copy()),
            ModelTraceObservation::Reproduced { .. }
        ));
    }
}

/// The ample set `por` chooses at `state` among the enabled transitions
/// `enabled`, by operation, when every successor is undiscovered.
fn ample_at(por: &Por<'_, '_>, system: &ModelSystem<'_>, state: &ModelSimState) -> Vec<String> {
    let mut enabled: Vec<ModelTransition> = system
        .successors(state, &mut TestRoot::new().exec())
        .expect("the state expands")
        .successors
        .into_iter()
        .map(|(transition, _)| transition)
        .collect();
    enabled.sort();
    enabled.dedup();
    let mut chosen: Vec<String> = por
        .ample(state, &enabled, &|_| true, &mut TestRoot::new().exec())
        .expect("an ample set")
        .iter()
        .map(operation_of)
        .collect();
    chosen.sort();
    chosen
}

/// FR-157-AC-2: why the rule matters. With `arm` and `arm2` invisible,
/// `{arm}` satisfies C0 to C3 at `(F,F,F,F)` and wins the tie with
/// `{toggle}` on canonical order, and the only accepting cycle left starves
/// `go` while it is enabled, so the filter would reject it and the run would
/// return `Holds`. The test computes both choices through the visibility
/// function: `{toggle}` with the fairness set and `{arm}` with the empty one.
#[trace("TC-578", "FR-157-AC-2")]
#[test]
fn without_fairness_visibility_the_arming_ample_set_would_hide_the_violation() {
    let fixture = gate(Guard::Pre, false, &OPENS);
    let holder = GatePor::new(&fixture, 0);
    let start = fixture.start();
    let weak = holder.por(0);
    let none = holder.por(1);
    assert_eq!(ample_at(&weak, &holder.system, &start), ["toggle"]);
    assert_eq!(ample_at(&none, &holder.system, &start), ["arm"]);
    let mut visible = visible_operations(&none, &holder.system, &start);
    visible.sort();
    assert_eq!(visible, ["go"]);
    // The AC-1 run, whose fairness set is the first clause's, is refuted.
    let outcome = fixture.run(Some(0), done(), reduced()).expect("checks");
    assert!(matches!(outcome, ModelCheckOutcome::Violated { .. }));
}

/// FR-156-AC-4: the candidate seeded by `arm` holds `arm`, `arm2` and `go`
/// (`arm2` is disabled at the initial state, and the writer of its enabling
/// footprint, `arm`, and the transition that reads what `arm` writes, `go`,
/// are in it), with enabled part `{arm}`; two runs choose equal ample sets
/// and return equal outcomes.
#[trace("TC-577", "FR-156-AC-4")]
#[test]
fn the_candidate_reaches_through_a_disabled_member_and_the_choice_is_deterministic() {
    let fixture = gate(Guard::Pre, false, &OPENS);
    let holder = GatePor::new(&fixture, 0);
    let por = holder.por(0);
    let start = fixture.start();
    let enabled: Vec<ModelTransition> = {
        let mut enabled: Vec<_> = holder
            .system
            .successors(&start, &mut TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .map(|(transition, _)| transition)
            .collect();
        enabled.sort();
        enabled
    };
    let arm = named(&holder.system, &start, "arm");
    let root = TestRoot::new();
    let mut exec = root.exec();
    let mut candidate: Vec<String> = por
        .candidate_seeded_by(&start, &enabled, &arm, &mut exec)
        .expect("a candidate")
        .iter()
        .map(operation_of)
        .collect();
    candidate.sort();
    assert_eq!(candidate, ["arm", "arm2", "go"]);

    let first = ample_sets(&holder.system, &por, gate_state, labelled);
    let second = ample_sets(&holder.system, &holder.por(0), gate_state, labelled);
    assert_eq!(first, second);
    let first = fixture.run(Some(0), done(), reduced()).expect("checks");
    let second = fixture.run(Some(0), done(), reduced()).expect("checks");
    let (
        ModelCheckOutcome::Violated {
            counterexample: first_witness,
            stats: first_stats,
        },
        ModelCheckOutcome::Violated {
            counterexample: second_witness,
            stats: second_stats,
        },
    ) = (first, second)
    else {
        panic!("the deterministic runs both refute the claim");
    };
    assert_eq!(first_witness, second_witness);
    assert_eq!(first_stats, second_stats);
}

/// FR-156-AC-4's closure through a disabled member, over the `Gate` with an
/// added enabled `touch()` framed `modifies self.d`: the candidate seeded by
/// `touch` holds `arm2` (dependent on it through `d`) and, through `arm2`'s
/// enabling footprint, `arm`, which writes `c` and is independent of `touch`.
/// Its enabled part is `{touch, arm}`; without the closure it is `{touch}`.
#[trace("TC-577", "FR-156-AC-4")]
#[test]
fn the_candidate_holds_the_writers_of_a_disabled_members_enabling_footprint() {
    let fixture = gate_with(Guard::Pre, false, true, &OPENS);
    let holder = GatePor::new(&fixture, 0);
    let por = holder.por(0);
    let start = fixture.start();
    let mut enabled: Vec<ModelTransition> = holder
        .system
        .successors(&start, &mut TestRoot::new().exec())
        .expect("expands")
        .successors
        .into_iter()
        .map(|(transition, _)| transition)
        .collect();
    enabled.sort();
    let touch = named(&holder.system, &start, "touch");
    let root = TestRoot::new();
    let mut exec = root.exec();
    let candidate = por
        .candidate_seeded_by(&start, &enabled, &touch, &mut exec)
        .expect("a candidate");
    let mut names: Vec<String> = candidate.iter().map(operation_of).collect();
    names.sort();
    assert_eq!(names, ["arm", "arm2", "go", "touch"]);
    let mut enabled_part: Vec<String> = candidate
        .iter()
        .filter(|transition| enabled.contains(transition))
        .map(operation_of)
        .collect();
    enabled_part.sort();
    assert_eq!(enabled_part, ["arm", "touch"]);
}

/// FR-155-AC-7's candidate clause and FR-162: `spawn(y)` creates an `Item`
/// and writes the membership of any item, which `touch(d)` reads, though no
/// state holds `d` yet; the candidate seeded by `spawn(y)` holds the disabled
/// `touch(d)`. `cancel(x)` deletes `x`, and `probe(y, d, x)` over the absent
/// `d` reads the membership of `x`, so the candidate seeded by `cancel(x)`
/// holds it too. Without it the initial state's ample set `{cancel(x)}`
/// would hide the deadlock the probe leads to.
#[trace("TC-1075", "FR-155-AC-7")]
#[test]
fn the_candidate_holds_transitions_over_objects_no_state_holds_yet() {
    let fixture = por_world::makers(&[]);
    let system = fixture.system();
    let start = fixture.start();
    let por = Por::new(&system, None, &[], &[], None, &TestRoot::new().exec())
        .expect("the footprints derive");
    let mut enabled: Vec<ModelTransition> = system
        .successors(&start, &mut TestRoot::new().exec())
        .expect("expands")
        .successors
        .into_iter()
        .map(|(transition, _)| transition)
        .collect();
    enabled.sort();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let mut candidate_of = |operation: &str| {
        let seed = enabled
            .iter()
            .find(|transition| operation_of(transition) == operation)
            .unwrap_or_else(|| panic!("{operation} is enabled"));
        let mut names: Vec<String> = por
            .candidate_seeded_by(&start, &enabled, seed, &mut exec)
            .expect("a candidate")
            .iter()
            .map(operation_of)
            .collect();
        names.sort();
        names
    };
    assert!(candidate_of("spawn").contains(&"touch".to_owned()));
    assert!(candidate_of("cancel").contains(&"probe".to_owned()));
}

/// FR-157-AC-3: with the empty fairness set no fairness visibility applies,
/// the ample sets are `{arm}` at `(F,F,F,F)` and `{arm2}` at `(F,T,F,F)`, and
/// the reduced run returns `Violated` with the stem `arm, arm2` and the loop
/// `toggle, toggle`; the unreduced run returns `Violated` with an empty stem
/// and the same loop. Both replay.
#[trace("TC-579", "FR-157-AC-3")]
#[test]
fn with_no_fairness_the_arming_ample_sets_remain_and_the_violation_is_found() {
    let fixture = gate(Guard::Pre, false, &OPENS);
    let holder = GatePor::new(&fixture, 1);
    let por = holder.por(1);
    let (states, _) = ample_sets(&holder.system, &por, gate_state, labelled);
    assert_eq!(
        states[0],
        ((false, false, false, false), vec!["arm".to_owned()])
    );
    let armed = states
        .iter()
        .find(|(state, _)| *state == (false, true, false, false))
        .expect("(F,T,F,F) is stored");
    assert_eq!(armed.1, ["arm2".to_owned()]);

    let reduced_run = fixture.run(Some(1), done(), reduced()).expect("checks");
    let plain = fixture
        .run(Some(1), done(), Reductions::default())
        .expect("checks");
    let shapes: Vec<_> = [&reduced_run, &plain]
        .into_iter()
        .map(|outcome| {
            let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
                panic!("expected a violation, got {outcome:?}");
            };
            assert!(matches!(
                fixture.replay(Some(1), counterexample.as_ref().fixture_copy()),
                ModelTraceObservation::Reproduced { .. }
            ));
            (
                counterexample.lasso.as_ref().expect("a lasso").entry,
                counterexample
                    .prefix
                    .iter()
                    .map(|step| operation_of(&step.transition))
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    // Reduced: the stem `arm, arm2`, then the loop `toggle, toggle`.
    assert_eq!(shapes[0].0, 2);
    assert_eq!(shapes[0].1, ["arm", "arm2", "toggle", "toggle"]);
    // Unreduced: an empty stem and the loop `toggle, toggle`.
    assert_eq!(shapes[1].0, 0);
    assert_eq!(shapes[1].1, ["toggle", "toggle"]);
}

/// FR-157-AC-5 and ADR-021 §7.6's second vector: with `go`'s guard moved
/// into its postcondition (`not self.done`, then `self.done and pre(self.c)
/// and pre(self.d)`), `go(g)`'s enabling footprint still holds `Field{g, c}`
/// and `Field{g, d}`, so `arm` and `arm2` stay visible, the ample set at
/// `(F,F,F,F)` is `{toggle}`, and the run returns `Violated` with the loop
/// `toggle, toggle`, as the unreduced run does.
#[trace("TC-617", "FR-157-AC-5")]
#[test]
fn a_guard_in_a_postcondition_keeps_the_arming_operations_visible() {
    let fixture = gate(Guard::Post, false, &OPENS);
    let holder = GatePor::new(&fixture, 0);
    let por = holder.por(0);
    let start = fixture.start();
    let mut visible = visible_operations(&por, &holder.system, &start);
    visible.sort();
    assert_eq!(visible, ["arm", "arm2", "go"]);
    assert_eq!(ample_at(&por, &holder.system, &start), ["toggle"]);
    for selection in [reduced(), Reductions::default()] {
        let outcome = fixture.run(Some(0), done(), selection).expect("checks");
        let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
            panic!("expected a violation, got {outcome:?}");
        };
        assert_eq!(counterexample.lasso.as_ref().expect("a lasso").entry, 0);
        assert_eq!(
            fixture
                .positions(counterexample)
                .iter()
                .map(gate_state)
                .collect::<Vec<_>>(),
            [
                (false, false, false, false),
                (true, false, false, false),
                (false, false, false, false)
            ]
        );
    }
}

/// FR-157-AC-6: with an operation `spawn()` framed `creates Gate`, under
/// `fair weak whole go`, `spawn` writes `AnyMembership{gates}`, which meets
/// `Membership{gates, g}` in `go(g)`'s enabling footprint, so `spawn` is
/// visible.
#[trace("TC-617", "FR-157-AC-6")]
#[test]
fn a_creation_that_adds_a_member_to_a_whole_class_is_visible() {
    let fixture = gate(
        Guard::Pre,
        true,
        &["fair weak whole M::Gate::go; eventually holds(x.done)"],
    );
    let holder = GatePor::new(&fixture, 0);
    let por = holder.por(0);
    let start = fixture.start();
    let spawn = named(&holder.system, &start, "spawn");
    assert!(por
        .visible(&start, &spawn, &mut TestRoot::new().exec())
        .expect("visibility"));
    let toggle = named(&holder.system, &start, "toggle");
    assert!(!por
        .visible(&start, &toggle, &mut TestRoot::new().exec())
        .expect("visibility"));
}

/// The model half of FR-157-AC-4, whose `ProtocolSystem` half is not built:
/// with `fair weak each go` the classes are one identity each, and AC-1's
/// visibility and verdict are unchanged.
#[trace("TC-579")]
#[test]
fn each_granularity_leaves_the_visibility_and_verdict_unchanged() {
    let fixture = gate(Guard::Pre, false, &OPENS);
    let holder = GatePor::new(&fixture, 2);
    let por = holder.por(2);
    let start = fixture.start();
    let mut visible = visible_operations(&por, &holder.system, &start);
    visible.sort();
    assert_eq!(visible, ["arm", "arm2", "go"]);
    let outcome = fixture.run(Some(2), done(), reduced()).expect("checks");
    assert!(matches!(outcome, ModelCheckOutcome::Violated { .. }));
}

/// POR-11 holds for strong constraints as for weak: under `fair strong go`
/// the same transitions are visible and the reduced run returns the
/// unreduced run's verdict, a fair lasso that never enables `go`.
#[trace("TC-578")]
#[test]
fn a_strong_constraint_makes_the_same_writes_visible() {
    let fixture = gate(Guard::Pre, false, &OPENS);
    let holder = GatePor::new(&fixture, 3);
    let por = holder.por(3);
    let start = fixture.start();
    let mut visible = visible_operations(&por, &holder.system, &start);
    visible.sort();
    assert_eq!(visible, ["arm", "arm2", "go"]);
    assert_eq!(ample_at(&por, &holder.system, &start), ["toggle"]);
    for selection in [reduced(), Reductions::default()] {
        let outcome = fixture.run(Some(3), done(), selection).expect("checks");
        let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
            panic!("expected a violation, got {outcome:?}");
        };
        assert!(matches!(
            fixture.replay(Some(3), counterexample.as_ref().fixture_copy()),
            ModelTraceObservation::Reproduced { .. }
        ));
    }
}

// ---------------------------------------------------------------------------
// The ring (FR-156-AC-3)
// ---------------------------------------------------------------------------

pub(crate) fn below_two() -> Vec<por_world::Atom> {
    vec![Box::new(|state, key| {
        por_world::number(state, "counters", key, "Counter/v").map(|v| v < 2)
    })]
}

/// FR-156-AC-3: the claim `always holds(q.v < 2)` makes `bump(q)` visible.
/// The ample set is `{step(r)}` at `(r=0, q=0)` and `(1, 0)`; at `(2, 0)`
/// the candidate `{step(r)}` reaches the discovered `(0, 0)`, fails C3, and
/// the state is fully expanded, so `bump(q)` is explored. The run returns
/// `Violated` at `q.v = 2` with the six-step prefix `step, step, bump, step,
/// step, bump`, which replays; the unreduced run also returns `Violated`.
#[trace("TC-577", "FR-156-AC-3", "FR-1097-AC-23")]
#[test]
fn the_breadth_first_proviso_prevents_ignoring_a_visible_transition() {
    let fixture = ring(&["always holds(x.v < 2)"]);
    let system = fixture.system();
    let (letters, nodes) = fixture.letters(0, below_two());
    let nodes = source_formula_nodes(&nodes);
    let instances = [ModelInstance {
        population: por_world::key("counters"),
        key: "q".to_owned(),
    }];
    let por = Por::new(
        &system,
        Some(Atoms {
            letters: &letters,
            nodes: &nodes,
            guarded: false,
        }),
        &instances,
        fixture.clause(0).fairness(),
        None,
        &TestRoot::new().exec(),
    )
    .expect("the footprints derive");
    let parent = fixture.start();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let key_of = |state: &ModelSimState| {
        system
            .state_key(state, IdentityLimits::default(), &root.exec())
            .expect("the target encodes")
            .0
    };
    let mut successors = system
        .successors(&parent, &mut exec)
        .expect("the parent expands")
        .successors
        .into_iter()
        .map(|(label, target)| (label, key_of(&target)))
        .collect::<Vec<_>>();
    successors.sort_by(|(left, _), (right, _)| left.cmp(right));
    let enabled: Vec<_> = successors.iter().map(|(label, _)| label.clone()).collect();
    let mut discovered = std::collections::BTreeSet::from([key_of(&parent)]);
    let choose = |discovered: &std::collections::BTreeSet<_>, exec: &mut EvalContext<'_>| {
        let fresh = |label: &ModelTransition| {
            successors
                .iter()
                .filter(|(held, _)| held == label)
                .all(|(_, key)| !discovered.contains(key))
        };
        por.ample(&parent, &enabled, &fresh, exec)
            .expect("an ample set")
    };
    let tentative = choose(&discovered, &mut exec);
    assert_eq!(
        tentative.iter().map(operation_of).collect::<Vec<_>>(),
        ["step"]
    );
    // An earlier parent publishes the target after the tentative choice.
    let (_, target) = successors
        .iter()
        .find(|(label, _)| tentative.contains(label))
        .expect("the tentative successor exists");
    discovered.insert(target.clone());
    assert!(enabled.iter().any(|label| operation_of(label) == "bump"));
    assert_eq!(choose(&discovered, &mut exec), enabled);

    let (states, _) = ample_sets(&system, &por, ring_state, labelled);
    let stored = |state: (i64, i64)| {
        states
            .iter()
            .find(|(held, _)| *held == state)
            .unwrap_or_else(|| panic!("{state:?} is stored"))
            .1
            .clone()
    };
    assert_eq!(stored((0, 0)), ["step"]);
    assert_eq!(stored((1, 0)), ["step"]);
    let mut full = stored((2, 0));
    full.sort();
    assert_eq!(full, ["bump", "step"]);

    let outcome = fixture
        .run(Some(0), below_two(), reduced())
        .expect("checks");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    assert_eq!(counterexample.prefix.len(), 6);
    let names: Vec<String> = counterexample
        .prefix
        .iter()
        .map(|step| operation_of(&step.transition))
        .collect();
    assert_eq!(names, ["step", "step", "bump", "step", "step", "bump"]);
    assert!(matches!(
        fixture.replay(Some(0), counterexample.as_ref().fixture_copy()),
        ModelTraceObservation::Reproduced { .. }
    ));
    let plain = fixture
        .run(Some(0), below_two(), Reductions::default())
        .expect("checks");
    assert!(matches!(plain, ModelCheckOutcome::Violated { .. }));
}

// ---------------------------------------------------------------------------
// ADR-021 §7.6's vectors (FR-156-AC-5 and AC-6, FR-155-AC-6)
// ---------------------------------------------------------------------------

/// Run `fixture`'s claim unreduced and under partial-order reduction: both
/// return `Violated` with the same operations, the same kind of
/// counterexample and the same number of product states (§7.6: the reduced
/// run refutes "as the unreduced run does", where a footprint without the
/// membership, referrer or navigation reads would prove it), and each
/// counterexample replays or, for an undefined evaluation, re-executes.
fn vector(
    fixture: &Fixture,
    atoms: fn() -> Vec<por_world::Atom>,
) -> (Vec<String>, CounterexampleKind) {
    let runs: Vec<(Vec<String>, CounterexampleKind, u64)> = [reduced(), Reductions::default()]
        .into_iter()
        .map(|selection| {
            let outcome = fixture.run(Some(0), atoms(), selection).expect("checks");
            let ModelCheckOutcome::Violated {
                counterexample,
                stats,
            } = outcome
            else {
                panic!("expected a violation, got {outcome:?}");
            };
            // An undefined evaluation's prefix re-executes on the subject.
            if matches!(
                counterexample.kind,
                CounterexampleKind::UndefinedEvaluation(_)
            ) {
                assert_eq!(
                    fixture.positions(&counterexample).len(),
                    counterexample.prefix.len() + 1
                );
            } else {
                assert!(matches!(
                    fixture.replay(Some(0), counterexample.as_ref().fixture_copy()),
                    ModelTraceObservation::Reproduced { .. }
                ));
            }
            (
                counterexample
                    .prefix
                    .iter()
                    .map(|step| operation_of(&step.transition))
                    .collect(),
                counterexample.kind,
                stats.product_states,
            )
        })
        .collect();
    assert_eq!(runs[0], runs[1], "the reduced run is the unreduced run");
    let (steps, kind, _) = runs.into_iter().next().expect("one compared run");
    (steps, kind)
}

/// FR-156-AC-5 and FR-155-AC-5's guard in a postcondition: the initial state
/// is fully expanded because `boom`'s enabling footprint holds the field of
/// any cell its postcondition reads, so `set` joins the candidate seeded by
/// `disarm`; the run returns `Violated` with the prefix `set, boom`.
#[trace("TC-589", "FR-156-AC-5")]
#[test]
fn a_guard_in_a_postcondition_expands_the_initial_state() {
    let (operations, kind) = vector(&por_world::guard_in_postcondition(), por_world::no_alarm);
    assert_eq!(operations, ["set", "boom"]);
    assert!(matches!(kind, CounterexampleKind::Formula));
}

/// FR-156-AC-6: deleting the receiver. `cancel(j)` writes the membership of
/// `j`, which `boom(j)` reads, so `{cancel(j)}` is not an ample set and the
/// run returns `Violated` by `boom(j)`.
#[trace("TC-589", "FR-156-AC-6")]
#[test]
fn deleting_the_receiver_is_dependent_on_the_transitions_that_read_it() {
    let (operations, _) = vector(&por_world::deleting_the_receiver(), por_world::not_bad);
    assert_eq!(operations, ["boom"]);
}

/// FR-156-AC-6: a type-wide delete. `cancel(m)` writes the membership of any
/// job, which meets `boom(j)`'s receiver membership, so `{cancel(m)}` is not
/// an ample set and the run returns `Violated` by `boom(j)`, never `Holds`.
#[trace("TC-589", "FR-156-AC-6")]
#[test]
fn a_type_wide_delete_is_dependent_on_every_job() {
    let (operations, _) = vector(&por_world::deleting_any_job(), por_world::not_bad);
    assert_eq!(operations, ["boom"]);
}

/// FR-156-AC-6: a delete blocked by a reference. `unlink(j)` writes the
/// referrer field `cancel(k)`'s enabling footprint holds, so `{lock(k)}` is
/// not an ample set and the run returns `Violated` with `UndefinedEvaluation`
/// after `unlink, cancel`.
#[trace("TC-589", "FR-156-AC-6")]
#[test]
fn a_delete_blocked_by_a_reference_reads_the_referrer_field() {
    let (operations, kind) = vector(&por_world::blocked_delete(), por_world::zero_x);
    assert_eq!(operations, ["unlink", "cancel"]);
    assert!(matches!(kind, CounterexampleKind::UndefinedEvaluation(_)));
}

/// FR-156-AC-6: a navigation through a rewritten reference. `point` writes
/// the intermediate field `boom` reads, so `{disarm}` is not an ample set and
/// the run returns `Violated` by `point, boom`.
#[trace("TC-589", "FR-156-AC-6")]
#[test]
fn a_navigation_reads_the_intermediate_reference_field() {
    let (operations, _) = vector(&por_world::navigation(), por_world::no_alarm);
    assert_eq!(operations, ["point", "boom"]);
}

/// FR-155-AC-6: a postcondition reading through `result` reads the field on
/// any object and the any-object membership of the result's population, so
/// `set` joins the candidate seeded by `disarm` and the run returns
/// `Violated` by `set, pick`.
#[trace("TC-589", "FR-155-AC-6")]
#[test]
fn a_postcondition_reading_through_result_reads_the_result_population() {
    let (operations, _) = vector(&por_world::result_read(), por_world::no_alarm);
    assert_eq!(operations, ["set", "pick"]);
}

// ---------------------------------------------------------------------------
// Partial-order reduction with symmetry (FR-162-AC-3)
// ---------------------------------------------------------------------------

/// §7.2's subject with `counters` declared `symmetric`.
fn symmetric_bumps() -> World {
    let shape = Shape {
        symmetric: true,
        max: 2,
        link: false,
    };
    World::new(
        shape,
        BUMPS,
        &[Clause {
            profile: INFINITE,
            formula: REACHES_TWO,
        }],
        &[start([0, 0, 0])],
        &KEYS,
    )
}

fn both() -> Reductions {
    Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: counters(),
            classes: vec![KEYS.iter().map(|key| (*key).to_owned()).collect()],
        }],
        partial_order: true,
        ..Reductions::default()
    }
}

/// FR-162-AC-3: with `counters` annotated `symmetric`, `[[a, b, c]]` and
/// partial-order reduction, the instance `x = a` (group `{id, (b c)}`) stores
/// 7 model states, `(0,0,0)`, `(0,0,1)`, `(0,1,1)`, `(0,1,2)`, `(0,2,2)`,
/// `(1,2,2)` and `(2,2,2)`, with every edge's permutation mapping the
/// concrete successor to its canonical target; the run proves the claim and
/// settles `Proved{Reduced{[Symmetry{..}, PartialOrder{BreadthFirstRevisit}]},
/// Uncertified}`. Two runs retain equal edge lists.
#[trace("TC-587", "FR-162-AC-3", "FR-162-AC-4")]
#[test]
fn symmetry_and_partial_order_reduce_together_on_canonical_states() {
    let world = symmetric_bumps();
    let system = world.system();
    let (letters, nodes) = world.letters(0, vec![atom(|v| Some(v == 2))]);
    let letters = (letters, source_formula_nodes(&nodes));
    let instances = counter_instance("a");
    let por = counters_por(&world, &system, &letters, &instances);
    let stabiliser = SymmetryGroup {
        classes: vec![SymmetryClass {
            population: counters(),
            keys: vec!["b".to_owned(), "c".to_owned()],
        }],
    };
    let retain = || {
        retain_reduced(
            &system,
            Reduction {
                group: &stabiliser,
                ample: Some(&ModelAmple(&por)),
            },
            ExplorationLimits::default(),
            IdentityLimits::default(),
            None,
            || false,
            &mut TestRoot::new().exec(),
        )
        .expect("the states encode")
        .graph
    };
    let graph = retain();
    assert_eq!(
        graph
            .states()
            .iter()
            .enumerate()
            .map(|(index, _)| {
                values(
                    &graph
                        .state_at(
                            &system,
                            graph.id_at(index).expect("retained graph issues ids"),
                            &TestRoot::new().exec(),
                        )
                        .expect("metadata restores each state"),
                )
            })
            .collect::<Vec<_>>(),
        [
            (0, 0, 0),
            (0, 0, 1),
            (0, 1, 1),
            (0, 1, 2),
            (0, 2, 2),
            (1, 2, 2),
            (2, 2, 2)
        ]
    );
    let again = retain();
    assert_eq!(graph.edges(), again.edges());
    // Every target is canonical: a concrete successor sorts its `b` and `c`.
    for edge in graph.edges() {
        let (_, b, c) = values(
            &graph
                .state_at(&system, edge.target, &TestRoot::new().exec())
                .expect("metadata restores each target"),
        );
        assert!(b <= c, "{b} <= {c}");
    }

    let outcome = world
        .run(
            Some(0),
            vec![atom(|v| Some(v == 2))],
            both(),
            None,
            ModelCheckLimits::default(),
        )
        .expect("checks");
    let ModelCheckOutcome::HoldsReduced { reductions, .. } = &outcome else {
        panic!("expected a reduced proof, got {outcome:?}");
    };
    assert!(matches!(
        reductions.as_slice(),
        [
            AppliedReduction::Symmetry { .. },
            AppliedReduction::PartialOrder {
                proviso: Proviso::BreadthFirstRevisit
            }
        ]
    ));
}

// ---------------------------------------------------------------------------
// Settling a partial-order run (FR-160)
// ---------------------------------------------------------------------------

/// FR-127's map over an outcome of `world`'s subject.
fn settle(world: &World, outcome: ModelCheckOutcome) -> fsl_replay::ModelCheckRecord {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    settle_model_check(
        outcome,
        fsl_replay::ModelSettlementRequest {
            limits: &ModelCheckLimits::default(),
            certificate: &fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
                |subject| {
                    fsl_analyze::analyze::checked_model_subject(subject, &TestRoot::new().exec())
                        .expect("the fixture proof bounds fit")
                },
                &world.subject(),
                &[],
                &ModelCheckItem::DeadlockFreedom,
                None,
                fsl_replay::SmtEncodingLimits::default(),
            )
            .expect("the certificate request names the subject's package and clause"),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut output_owner,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds")
}

fn run_reaches_two(
    world: &World,
    selection: Reductions,
    max_depth: Option<usize>,
    limits: ModelCheckLimits,
) -> ModelCheckOutcome {
    world
        .run(
            Some(0),
            vec![atom(|v| Some(v == 2))],
            selection,
            max_depth,
            limits,
        )
        .expect("checks")
}

/// FR-160-AC-1's partial-order row and FR-160-AC-7's completed proof: §7.2's
/// instance settles `proved`, `closed-scope`, `Proved{Reduced{[PartialOrder{
/// BreadthFirstRevisit}]}, Uncertified}`, success.
#[trace("TC-584", "FR-160-AC-1", "FR-160-AC-7")]
#[test]
fn a_completed_partial_order_proof_settles_as_a_reduced_proof() {
    let world = reaches_two();
    let outcome = run_reaches_two(&world, reduced(), None, ModelCheckLimits::default());
    let record = settle(&world, outcome);
    let TerminalValue::Proved {
        basis: ProofBasis::Reduced { reductions },
        certification: Certification::Uncertified,
    } = record.value()
    else {
        panic!("expected the proved reduced outcome");
    };
    assert_eq!(
        reductions.as_slice(),
        &[AppliedReduction::PartialOrder {
            proviso: Proviso::BreadthFirstRevisit,
        }]
    );
    assert_eq!(record.label(), ResultLabel::Proved);
    assert_eq!(record.basis(), SettlementBasis::ClosedScope);
    assert_eq!(record.value().category(), Category::Success);
}

/// FR-160-AC-3: §7.2's TP-4 instance with partial-order reduction and
/// `max_depth` 2 settles `inconclusive`, `unsettled`, `ReductionHorizon{
/// max_depth: 2}`, wire cause `reduction-horizon`; with symmetry only over
/// §7.1 and `max_depth` 1 it settles `BoundReached{depth: 1}`.
#[trace("TC-584", "FR-160-AC-3")]
#[test]
fn a_partial_order_run_to_its_horizon_settles_reduction_horizon() {
    let world = reaches_two();
    let outcome = run_reaches_two(&world, reduced(), Some(2), ModelCheckLimits::default());
    assert!(matches!(
        outcome,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::Horizon { max_depth: 2 },
            ..
        }
    ));
    let record = settle(&world, outcome);
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReductionHorizon { max_depth: 2 })
    ));
    assert_eq!(record.label(), ResultLabel::Inconclusive);
    assert_eq!(record.basis(), SettlementBasis::Unsettled);
    assert_eq!(
        InconclusiveCause::ReductionHorizon { max_depth: 2 }.as_str(),
        "reduction-horizon"
    );

    let configs = symmetric_bumps();
    let outcome = run_reaches_two(
        &configs,
        Reductions {
            symmetry: both().symmetry,
            ..Reductions::default()
        },
        Some(1),
        ModelCheckLimits::default(),
    );
    let record = settle(&configs, outcome);
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 1 })
    ));
}

/// FR-160-AC-7: §7.2's TP-4 instance with partial-order reduction and
/// `max_states` 3 stops before completing its method and settles V-7,
/// `incomplete`, never `failed`.
#[trace("TC-584", "FR-160-AC-7")]
#[test]
fn a_partial_order_run_a_limit_stops_settles_as_incomplete() {
    let world = reaches_two();
    let limits = ModelCheckLimits {
        limits: ExplorationLimits {
            max_states: 3,
            ..ExplorationLimits::default()
        },
        ..ModelCheckLimits::default()
    };
    let outcome = run_reaches_two(&world, reduced(), None, limits);
    assert!(matches!(
        &outcome,
        ModelCheckOutcome::Stopped { stop, .. }
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                && stop.bound == Some(3)
    ));
    let record = settle(&world, outcome);
    assert!(matches!(
        record.value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                && stop.bound == Some(3)
    ));
    assert_eq!(
        ModelCheckLimit::MaxStates.setting(),
        "model_check.max_states"
    );
}

/// FR-156 "Visibility": a transition is also visible when its write footprint
/// meets a location the state constraint reads, whatever the atoms read. §7.3's
/// `Low` reads `v` of every counter, so every bump is visible under it and
/// none is without it.
#[trace("TC-576", "FR-158-AC-2")]
#[test]
fn a_state_constraint_makes_the_transitions_it_reads_visible() {
    let shape = Shape {
        symmetric: false,
        max: 3,
        link: false,
    };
    let body = "pre Below using v on M::Counter::bump { self.v < 3 }\n\
         post Up using v on M::Counter::bump { self.v - pre(self.v) = 1 }\n\
         constraint Low using v on M::Counter at current { self.v <= 1 }\n";
    let world = World::new(shape, body, &[], &[start([0, 0, 0])], &KEYS);
    let system = world.system();
    // The constraint holds for every counter, so its reads are on any counter
    // and on the membership of any object of `counters`.
    assert_eq!(
        system
            .constraint_reads("Low", &TestRoot::new().exec())
            .expect("a footprint"),
        [
            Location::AnyField {
                field: counter_field()
            },
            Location::AnyMembership {
                population: counters()
            }
        ]
        .into()
    );
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let bumps: Vec<ModelTransition> = system
        .successors(&initial, &mut TestRoot::new().exec())
        .expect("expands")
        .successors
        .into_iter()
        .map(|(transition, _)| transition)
        .collect();
    assert_eq!(bumps.len(), 3);
    for (constraint, expected) in [(Some("Low"), true), (None, false)] {
        let por = Por::new(&system, None, &[], &[], constraint, &TestRoot::new().exec())
            .expect("the footprints derive");
        for bump in &bumps {
            assert_eq!(
                por.visible(&initial, bump, &mut TestRoot::new().exec())
                    .expect("visibility"),
                expected
            );
        }
    }
    // Every bump visible, nothing is left out: the run is the constrained run.
    let constrained = |partial_order| {
        world
            .run(
                None,
                vec![],
                Reductions {
                    partial_order,
                    constraint: Some("Low".to_owned()),
                    ..Reductions::default()
                },
                None,
                ModelCheckLimits::default(),
            )
            .expect("checks")
    };
    let with_partial_order = constrained(true);
    let without_partial_order = constrained(false);
    for outcome in [&with_partial_order, &without_partial_order] {
        let ModelCheckOutcome::Reduction {
            cause:
                ReductionCause::ConstraintReached {
                    boundary_states: 12,
                },
            stats,
        } = outcome
        else {
            panic!("expected the twelve-state constraint boundary, got {outcome:?}");
        };
        assert_eq!((stats.product_states, stats.product_edges), (20, 24));
    }
    assert_eq!(with_partial_order.stats(), without_partial_order.stats());

    // The frontier excludes the real deadlock, which takes all nine bumps.
    let plain = world
        .run(
            None,
            vec![],
            Reductions::default(),
            None,
            ModelCheckLimits::default(),
        )
        .expect("checks");
    let ModelCheckOutcome::Violated { counterexample, .. } = &plain else {
        panic!("expected the unconstrained deadlock, got {plain:?}");
    };
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    assert_eq!(counterexample.prefix.len(), 9);
    assert_eq!(
        world.positions(counterexample).last().map(values),
        Some((3, 3, 3))
    );
}

/// FSpec FR-383's pure-call rule reads the arguments and callee body. `Noop`
/// has neither arguments nor reads, so `spin` has only its receiver membership
/// and postcondition read of `g`. Both runs refute and replay the same claim.
#[trace("TC-587")]
#[test]
fn a_read_free_pure_call_preserves_the_footprint_and_replayed_refutation() {
    let fixture = por_world::call_in_a_precondition();
    let plain = fixture
        .run(Some(0), por_world::no_f(), Reductions::default())
        .expect("checks");
    assert!(matches!(plain, ModelCheckOutcome::Violated { .. }));
    let reduced = fixture
        .run(Some(0), por_world::no_f(), reduced())
        .expect("the pure call has a footprint");
    let ModelCheckOutcome::Violated {
        counterexample: plain,
        ..
    } = plain
    else {
        unreachable!("the unreduced run refutes")
    };
    let ModelCheckOutcome::Violated {
        counterexample: reduced,
        ..
    } = reduced
    else {
        panic!("the reduced run refutes: {reduced:?}")
    };
    for counterexample in [plain, reduced] {
        assert!(matches!(
            fixture.replay(Some(0), *counterexample),
            ModelTraceObservation::Reproduced {
                value: fsl_replay::ModelTraceValue::Truth(false),
                ..
            }
        ));
    }
    let system = fixture.system();
    let spin = named(&system, &fixture.start(), "spin");
    let receiver: serde_json::Value =
        serde_json::from_str(spin.receiver().expect("spin has a receiver"))
            .expect("the selected transition's canonical receiver");
    assert_eq!(receiver["type"], "reference");
    let object_type = &receiver["object_type"];
    assert!(
        object_type["owner_effective_type"].is_null(),
        "Maker is top-level"
    );
    let original = &object_type["original"];
    let object = ObjectReference::construct(
        UniverseId::construct(
            fsl_foundation::node_wire::node_key_from_json(
                &receiver["universe"],
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the receiver's actual universe"),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the fixture universe fits"),
        EffectiveId::construct(
            None,
            OriginalDeclarationKey::construct(
                original["package"]
                    .as_str()
                    .expect("the receiver's package")
                    .to_owned(),
                original["node"]
                    .as_str()
                    .expect("the receiver's type")
                    .to_owned(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the fixture declaration fits"),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the fixture type fits"),
        ObjectId::construct(
            receiver["identity"]
                .as_str()
                .expect("the receiver's identity")
                .to_owned(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the receiver's object id"),
    );
    let footprint = system
        .footprint(&spin, &TestRoot::new().exec())
        .expect("the actual spin footprint");
    let field = Location::Field {
        object: object.clone(),
        field: por_world::key("Maker/g"),
    };
    assert_eq!(footprint.writes, [field.clone()].into());
    assert_eq!(
        footprint.reads,
        [
            field,
            Location::Membership {
                population: por_world::key("makers"),
                object,
            },
        ]
        .into()
    );
    assert_eq!(footprint.enabling, footprint.reads);
}

/// FR-162's absent objects, end to end: reduced and unreduced runs agree on
/// the deadlock-freedom item and on a safety claim of a subject whose probe
/// is over an item no state holds yet.
#[trace("TC-587")]
#[test]
fn a_probe_over_an_absent_object_keeps_the_verdicts() {
    let fixture = por_world::makers(&["always holds(not x.f)"]);
    for clause in [None, Some(0)] {
        let atoms = || {
            if clause.is_some() {
                por_world::no_f()
            } else {
                Vec::new()
            }
        };
        let violated = |selection: Reductions| {
            matches!(
                fixture.run(clause, atoms(), selection),
                Ok(ModelCheckOutcome::Violated { .. })
            )
        };
        assert_eq!(violated(Reductions::default()), violated(reduced()));
    }
}

/// FR-126-AC-16 with FR-156-AC-1's subject: a guarded clause's `Atoms`
/// include the guard's footprint. The clause's one atom `holds(true)` reads
/// nothing and the guard is declared to read `x.v`, so for `x = a` `bump(a)`
/// is visible when the clause is guarded and invisible when it is not, and
/// `bump(b)` and `bump(c)` are invisible either way.
#[trace("TC-576", "FR-126-AC-16")]
#[test]
fn a_guards_footprint_makes_the_transitions_it_reads_visible() {
    let world = bumps(&[Clause {
        profile: INFINITE,
        formula: "eventually holds(true)",
    }]);
    let system = world.system();
    let (letters, provider_nodes) = world.letters(0, vec![atom(|_| Some(true))]);
    let nodes = source_formula_nodes(&provider_nodes);
    let letters = letters.guarded(
        atom(|v| Some(v >= 1)),
        Ok([SymbolicLocation::Field {
            object: FootprintObject::Receiver,
            field: counter_field(),
        }]
        .into()),
    );
    let instances = counter_instance("a");
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let visible = |guarded: bool, key: &str| {
        let por = Por::new(
            &system,
            Some(Atoms {
                letters: &letters,
                nodes: &nodes,
                guarded,
            }),
            &instances,
            world.clause(0).fairness(),
            None,
            &TestRoot::new().exec(),
        )
        .expect("the footprints derive");
        let transition = system
            .successors(&initial, &mut TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(_, state)| value(state, key) == 1)
            .expect("each counter bumps")
            .0;
        por.visible(&initial, &transition, &mut TestRoot::new().exec())
            .expect("visibility")
    };
    assert_eq!(
        (visible(true, "a"), visible(true, "b"), visible(true, "c")),
        (true, false, false)
    );
    assert_eq!(
        (
            visible(false, "a"),
            visible(false, "b"),
            visible(false, "c")
        ),
        (false, false, false)
    );
}

/// QSL-3482: a partial-order reduced liveness run must decide every
/// instance of `over`, as the unreduced run does (FR-160-AC-6). From
/// `(0,1,1)`, `eventually holds(x.v = 0)` holds for `a` at position 0 and is
/// violated for `b` and `c`, whose `v` never decreases: every behaviour ends
/// in the terminal stutter at `(2,2,2)` with `b.v = 2`. The first refuted
/// instance is `b`, so both runs settle `Violated` over `b` with a lasso
/// that replays.
#[trace("TC-886", "FR-160-AC-6")]
#[test]
fn partial_order_liveness_decides_every_instance() {
    let shape = Shape {
        symmetric: false,
        max: 2,
        link: false,
    };
    let world = World::new(
        shape,
        BUMPS,
        &[Clause {
            profile: INFINITE,
            formula: "eventually holds(x.v = 0)",
        }],
        &[start([0, 1, 1])],
        &KEYS,
    );
    for reductions in [Reductions::default(), reduced()] {
        assert_lasso_over(&world, reductions, "b");
    }
}

/// Clause 0 of `world`, whose atom is `v = 0`, is refuted over `over` under
/// `reductions` by a lasso that replays on the concrete subject.
fn assert_lasso_over(world: &World, reductions: Reductions, over: &str) {
    let atoms = || vec![atom(|v| Some(v == 0))];
    let outcome = world
        .run(
            Some(0),
            atoms(),
            reductions.clone(),
            None,
            ModelCheckLimits::default(),
        )
        .expect("checks");
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("expected a violation over `{over}` under {reductions:?}, got {outcome:?}");
    };
    assert_eq!(
        counterexample
            .over_binding
            .as_ref()
            .map(|binding| binding.key.as_str()),
        Some(over),
        "{reductions:?}"
    );
    assert!(counterexample.lasso.is_some(), "{reductions:?}");
    let replayed = world.replay_clause(0, *counterexample);
    assert!(
        matches!(
            &replayed,
            ModelTraceObservation::Reproduced {
                value: fsl_replay::ModelTraceValue::Truth(false),
                ..
            }
        ),
        "{reductions:?}: {replayed:?}"
    );
}

/// §7.2's three counters declared `symmetric`, from `start_at`, with
/// `formula`.
fn declared_bumps(formula: &str, start_at: [i64; 3]) -> World {
    let shape = Shape {
        symmetric: true,
        max: 2,
        link: false,
    };
    World::new(
        shape,
        BUMPS,
        &[Clause {
            profile: INFINITE,
            formula,
        }],
        &[start(start_at)],
        &KEYS,
    )
}

/// `[[a], [b, c]]` over `counters`, with or without partial-order reduction:
/// two orbits, `a` alone and then `{b, c}`.
fn two_orbits(partial_order: bool) -> Reductions {
    Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: counters(),
            classes: vec![vec!["a".to_owned()], vec!["b".to_owned(), "c".to_owned()]],
        }],
        partial_order,
        ..Reductions::default()
    }
}

/// QSL-3482: a symmetry-reduced liveness run must decide every orbit. From
/// `(0,1,1)`, `eventually holds(x.v = 0)` holds for the orbit `{a}` and is
/// violated for the orbit `{b, c}`, whose `v` never decreases. The unreduced,
/// the symmetry and the combined run all settle `Violated` over `b`, each
/// with a lasso that replays.
#[trace("TC-886", "FR-160-AC-6")]
#[test]
fn symmetric_liveness_decides_every_orbit() {
    let world = declared_bumps("eventually holds(x.v = 0)", [0, 1, 1]);
    for reductions in [Reductions::default(), two_orbits(false), two_orbits(true)] {
        assert_lasso_over(&world, reductions, "b");
    }
}

/// QSL-3482: the lasso of a later orbit concretises through that orbit's
/// stabiliser. §7.1's cycling counters from `(0,0,1)`, classes
/// `[[a, b], [c]]`: `eventually holds(x.v = 0)` holds for the orbit `{a, b}`
/// at position 0 and is violated for `c`, whose orbit's stabiliser swaps `a`
/// and `b`, by a loop that never bumps `c`.
#[trace("TC-886", "FR-160-AC-6")]
#[test]
fn a_later_orbit_lasso_concretises_and_replays() {
    let world = crate::reduction::cycle(
        true,
        &[[0, 0, 1]],
        &[Clause {
            profile: INFINITE,
            formula: "eventually holds(x.v = 0)",
        }],
    );
    let orbits = |partial_order: bool| Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: counters(),
            classes: vec![vec!["a".to_owned(), "b".to_owned()], vec!["c".to_owned()]],
        }],
        partial_order,
        ..Reductions::default()
    };
    for reductions in [
        Reductions::default(),
        reduced(),
        orbits(false),
        orbits(true),
    ] {
        assert_lasso_over(&world, reductions, "c");
    }
}

/// QSL-3482: a symmetry-reduced proof covers every orbit. From `(0,0,0)`,
/// `eventually holds(x.v = 2)` holds for all three counters. The product of
/// `a`, up to the swap of `b` and `c`, has `a.v` in {0, 1} times the 6
/// unordered pairs of `{b.v, c.v}`: 12 states. The product of `b`, under the
/// trivial stabiliser, has `b.v` in {0, 1} times 3 values of `a.v` times 3 of
/// `c.v`: 18 states. The unreduced run stores 18 for each of 3 instances.
#[trace("TC-886", "FR-160-AC-6")]
#[test]
fn a_symmetric_liveness_proof_covers_every_orbit() {
    let world = declared_bumps(REACHES_TWO, [0, 0, 0]);
    let run = |reductions: Reductions| {
        world
            .run(
                Some(0),
                vec![atom(|v| Some(v == 2))],
                reductions,
                None,
                ModelCheckLimits::default(),
            )
            .expect("checks")
    };
    let reduced = run(two_orbits(false));
    let ModelCheckOutcome::HoldsReduced { reductions, stats } = reduced else {
        panic!("expected a reduced proof, got {reduced:?}");
    };
    let orbits: Vec<Vec<String>> = reductions
        .into_iter()
        .map(|reduction| match reduction {
            AppliedReduction::Symmetry { orbit, .. } => orbit,
            other => panic!("expected a symmetry reduction, got {other:?}"),
        })
        .collect();
    assert_eq!(orbits, [vec!["a"], vec!["b", "c"]]);
    assert_eq!(stats.product_states, 12 + 18);

    let unreduced = run(Reductions::default());
    let ModelCheckOutcome::Holds { stats, .. } = unreduced else {
        panic!("expected a proof, got {unreduced:?}");
    };
    assert_eq!(stats.product_states, 3 * 18);
}

/// ADR-021 RV-5: a reduced liveness run that cut the graph at an undefined
/// letter it then did not store proves nothing.
#[trace("FR-160-AC-6")]
#[test]
fn partial_order_liveness_never_proves_past_an_undefined_letter() {
    let world = reaches_two();
    for reductions in [Reductions::default(), reduced()] {
        let atoms = vec![atom(|v| match v {
            0 => Some(false),
            1 => None,
            _ => Some(true),
        })];
        let outcome = world
            .run(
                Some(0),
                atoms,
                reductions.clone(),
                None,
                ModelCheckLimits::default(),
            )
            .expect("checks");
        assert!(
            !format!("{outcome:?}").starts_with("Holds"),
            "{reductions:?}: {outcome:?}"
        );
    }
}
