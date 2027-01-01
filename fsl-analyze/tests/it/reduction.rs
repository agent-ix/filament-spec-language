// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-021 (FR-151, FR-152, FR-158 to FR-160, FR-162): symmetry reduction
//! and state constraints on EN-1's safety items, over the subjects of
//! `crate::reduction_world`.
//!
//! ADR-021 §7.1's ConfigVersion subject is written here as three `Counter`
//! objects whose `bump` advances `v` modulo 3 (`CYCLE`); §7.3's as three
//! counters over `Int[0, 3]` that `bump` increments below 3 (`COUNT`). Every
//! counterexample is read back by re-executing its steps through
//! `ModelSystem`. Liveness items under a reduction, partial-order reduction
//! (`crate::partial_order`) and the obligation identity are not covered here.

mod completion_boundaries;

use crate::route::TestRoot;
use std::collections::{BTreeMap, BTreeSet};

use filament_semantic_value::catalog::Category;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::fairness::PropertyForm;
use fsl_analyze::model_check::{
    admit, check_model, generators, instance_groups, not_preserving, preserves, unoffered,
    ModelCheckRefusal, ModelCheckRequest, SubjectContext, TableForm,
};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{explore_model, ModelSimState, ModelSystem};
use fsl_eval::simulation::{
    ConstraintValue, Expansion, ExpansionFailure, ExplorationLimits, OfferedReductions, Outcome,
    Permutation, SymmetryClass, SymmetryGroup, TransitionSystem,
};
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::ReductionKind;
use fsl_replay::{
    settle_model_check, AppliedReduction, Certification, CounterexampleKind, IncompleteCause,
    InconclusiveCause, ModelCheckItem, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome,
    ModelTraceObservation, ModelTraceValue, ProofBasis, ReductionCause, ResultLabel, RunStats,
    SettlementBasis, SymmetryBrokenCause, SymmetryRefusal, TerminalValue, UnavailabilityCause,
    UndefinedLocus,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_route::model_request::ModelRequest;
use fsl_route::reductions::{Reductions, SymmetryDeclaration};
use ix_trace_rs::trace;

use crate::reduction_world::{
    atom, counters, linked, spares, start, value, values, Atom, Clause, Shape, World, BOUNDED,
    INFINITE,
};

/// ADR-021 §7.1's update, modulo 3.
pub(crate) const CYCLE: &str = "post Cycle using v on M::Counter::bump { \
     (pre(self.v) < 2 and self.v - pre(self.v) = 1) or (pre(self.v) = 2 and self.v = 0) }\n";

/// ADR-021 §7.3's increment below 3, with its constraints: `Low` (`v <= 1`),
/// `Wide` (`v <= 3`), `Started` (`v >= 1`) and `Odd`, undefined at `v = 2`.
const COUNT: &str = "pre Below using v on M::Counter::bump { self.v < 3 }\n\
     post Up using v on M::Counter::bump { self.v - pre(self.v) = 1 }\n\
     constraint Low using v on M::Counter at current { self.v <= 1 }\n\
     invariant Wide using v on M::Counter at current { self.v <= 3 }\n\
     constraint Started using v on M::Counter at current { self.v >= 1 }\n\
     constraint Odd using v on M::Counter at current { odd_value(self.v) }\n\
     function odd_value using v(n: Int[0, 3]): Boolean pure { 6 mod (2 - n) >= 0 }\n";

const KEYS: [&str; 3] = ["a", "b", "c"];

fn shape(symmetric: bool, max: u64) -> Shape {
    Shape {
        symmetric,
        max,
        link: false,
    }
}

/// §7.1's subject, annotated or not, from `starts`, with `clauses`.
pub(crate) fn cycle(symmetric: bool, starts: &[[i64; 3]], clauses: &[Clause<'_>]) -> World {
    let starts: Vec<_> = starts.iter().map(|values| start(*values)).collect();
    World::new(shape(symmetric, 2), CYCLE, clauses, &starts, &KEYS)
}

/// §7.3's subject, all counters at 0, with `clauses`.
pub(crate) fn count(clauses: &[Clause<'_>]) -> World {
    World::new_with_mode(
        shape(false, 3),
        COUNT,
        clauses,
        &[start([0, 0, 0])],
        &KEYS,
        CheckMode::Kernel,
    )
}

/// §7.3's subject with its named state constraints declared as constraints,
/// for runs that select `Low` or `Wide` under FR-158.
fn count_with_state_constraints(clauses: &[Clause<'_>]) -> World {
    let body = COUNT
        .replace("invariant Low", "constraint Low")
        .replace("invariant Wide", "constraint Wide");
    World::new_with_mode(
        shape(false, 3),
        &body,
        clauses,
        &[start([0, 0, 0])],
        &KEYS,
        CheckMode::Kernel,
    )
}

fn count_with_started_constraint(clauses: &[Clause<'_>]) -> World {
    let body = COUNT
        .replace("invariant Started", "constraint Started")
        .replace("invariant Odd", "constraint Odd");
    World::new_with_mode(
        shape(false, 3),
        &body,
        clauses,
        &[start([0, 0, 0])],
        &KEYS,
        CheckMode::Kernel,
    )
}

pub(crate) fn infinite(formula: &str) -> Clause<'_> {
    Clause {
        profile: INFINITE,
        formula,
    }
}

/// TC-581, FR-158-AC-6: a source `constraint` is a Constraint state clause
/// distinct from the neighboring invariant; S4 emits its node and the I2
/// reader admits the emitted package.
#[trace("TC-581", "FR-158-AC-6")]
#[test]
fn a_source_constraint_is_typed_and_selectable_by_name() {
    let body = "constraint Low using v on M::Counter at current { self.v <= 1 }\n\
                invariant Wide using v on M::Counter at current { self.v <= 3 }\n";
    let world = World::new(
        shape(false, 3),
        body,
        &[infinite("always holds(x.v <= 3)")],
        &[start([0, 0, 0])],
        &KEYS,
    );
    let graph = world.package.checker_record();
    assert_eq!(
        graph
            .checked()
            .state_clause("Low")
            .expect("Low is checked")
            .kind(),
        filament_semantic_value::temporal::StateClauseKind::Constraint
    );
    assert_eq!(
        graph
            .checked()
            .state_clause("Wide")
            .expect("Wide is checked")
            .kind(),
        filament_semantic_value::temporal::StateClauseKind::Invariant
    );
    let outcome = world
        .run(
            Some(0),
            vec![atom(|v| Some(v <= 3))],
            constraint("Low"),
            None,
            ModelCheckLimits::default(),
        )
        .expect("Low is accepted as the selected constraint");
    assert!(matches!(
        outcome,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::ConstraintReached { .. },
            ..
        }
    ));

    let low = graph
        .checked()
        .state_clause("Low")
        .expect("Low remains checked");
    let wide = graph
        .checked()
        .state_clause("Wide")
        .expect("Wide remains checked");
    let low_key = fsl_foundation::node_wire::node_key_to_json(
        low.identity(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the checked Low identity has a wire node key");
    assert_eq!(low_key["package"], "package");
    assert_eq!(low_key["path"][0], "state");
    assert_eq!(low_key["path"][1], "state_clause");
    assert_eq!(low_key["path"][2], "constraint");
    assert_eq!(
        low.parameters()
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["self"]
    );
    let occurrence = |clause: &filament_checked::model::state_clause::CheckedStateClause| {
        fsl_replay::OccurrenceKey::new(clause.identity().clone(), clause.claim().clone())
    };
    assert!(
        graph.requirements().get(&occurrence(wide)).is_some(),
        "Wide has a requirement record"
    );
    assert!(
        graph.requirements().get(&occurrence(low)).is_none(),
        "Low has no requirement record"
    );

    let emitted = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("S4 emits the checked unit");
    let emitted_bytes = emitted.package().bytes();
    let wire: serde_json::Value = serde_json::from_slice(emitted_bytes).expect("S4 JSON");
    let low_nodes: Vec<_> = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic nodes")
        .iter()
        .filter(|node| {
            node["node_tag"] == "state"
                && node["semantic_form"] == "state_clause"
                && node["body"]["operation"]["member"]["clause"] == "constraint"
        })
        .collect();
    let [low_node] = low_nodes.as_slice() else {
        panic!("S4 emits exactly one state clause node for Low: {low_nodes:?}");
    };
    assert_eq!(
        low_node["body"]["operation"]["member"],
        serde_json::json!({"kind": "state_clause", "clause": "constraint"})
    );
    let arguments = low_node["body"]["arguments"]
        .as_array()
        .expect("state clause arguments");
    assert_eq!(
        arguments[0]["members"]
            .as_array()
            .expect("self binding")
            .len(),
        1
    );
    let anchor_id = &arguments[1]["target"];
    let anchor = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic nodes")
        .iter()
        .find(|node| &node["node_id"] == anchor_id)
        .expect("the Counter anchor node is emitted");
    assert_eq!(anchor["node_tag"], "model");
    assert_eq!(anchor["semantic_form"], "object_type");
    assert_eq!(anchor["owner"]["node"], "ix://test/sym/Counter");
    let domain_bytes = crate::reduction_world::document(Shape {
        symmetric: false,
        max: 3,
        link: false,
    });
    let domain = fsl_model_intake::package_input(
        [domain_bytes.as_slice()],
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the model domain admits");
    fsl_package::admit_checked_package(
        emitted_bytes,
        &domain,
        fsl_package::V2ReadLimits::fixture(),
    )
    .expect("FSL I2 reads the emitted package");
}

/// TC-581, FR-158-AC-6: FR-109 evaluates `Low` as true over the initial
/// snapshot where every counter is zero.
#[trace("TC-581", "FR-158-AC-6")]
#[test]
fn a_clause_run_of_low_reports_true_at_the_zero_snapshot() {
    let world = World::new(
        shape(false, 3),
        "constraint Low using v on M::Counter at current { self.v <= 1 }\n\
         invariant Wide using v on M::Counter at current { self.v <= 3 }\n",
        &[],
        &[start([0, 0, 0])],
        &KEYS,
    );
    let report = world.run_state_clause("Low");
    assert!(
        matches!(
            report.disposition,
            fsl_replay::spine::ClauseDisposition::Evaluate(
                fsl_replay::spine::CallOutcome::Completed(fsl_replay::spine::CallValue::Boolean(
                    true
                ))
            )
        ),
        "{report:?}"
    );
}

fn keys(keys: &[&str]) -> Vec<String> {
    keys.iter().map(|key| (*key).to_owned()).collect()
}

fn class(population: &filament_checked::key::DeclarationKey, members: &[&str]) -> SymmetryClass {
    SymmetryClass {
        population: population.clone(),
        keys: keys(members),
    }
}

/// The declaration of `classes` over `counters`.
fn symmetry(classes: &[&[&str]]) -> Reductions {
    Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: counters(),
            classes: classes.iter().map(|class| keys(class)).collect(),
        }],
        ..Reductions::default()
    }
}

pub(crate) fn constraint(name: &str) -> Reductions {
    Reductions {
        constraint: Some(name.to_owned()),
        ..Reductions::default()
    }
}

fn partial_order() -> Reductions {
    Reductions {
        partial_order: true,
        ..Reductions::default()
    }
}

/// The permutation swapping `left` and `right` of `counters`.
fn swap(left: &str, right: &str) -> Permutation {
    Permutation::of(
        &counters(),
        [
            (left.to_owned(), right.to_owned()),
            (right.to_owned(), left.to_owned()),
        ],
    )
}

fn run(
    world: &World,
    clause: Option<usize>,
    atoms: Vec<Atom>,
    reductions: Reductions,
) -> ModelCheckOutcome {
    world
        .run(clause, atoms, reductions, None, ModelCheckLimits::default())
        .expect("checked")
}

/// POR has no symmetry closure to read. A nontrivial symmetry closure also
/// stops as soon as its initial orbits exceed the budget.
#[trace("TC-521", "FR-126-AC-26")]
#[test]
fn reductions_respect_max_states_during_initial_admission() {
    let world = cycle(
        true,
        &[[0, 0, 0], [0, 1, 1], [0, 2, 2], [1, 2, 2]],
        &[infinite("always holds(x.v <= 2)")],
    );
    for reductions in [partial_order(), symmetry(&[&["b", "c"]])] {
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = 1;
        let outcome = world
            .run(
                Some(0),
                vec![atom(|v| Some(v <= 2))],
                reductions,
                None,
                limits,
            )
            .expect("the reductions admit");
        assert!(
            matches!(
                &outcome,
                ModelCheckOutcome::Stopped {
                    stop,
                    ..
                } if stop.setting == Some(ModelCheckLimit::MaxStates.setting()) && stop.bound == Some(1)
            ),
            "{outcome:?}"
        );
        assert_eq!(outcome.stats().generated_model_initial_states, 1);
    }
}

/// Constraints and partial-order reduction already produce concrete paths:
/// neither may rewrite the witness while settling it through subject replay.
#[trace("FR-161-AC-4")]
#[test]
fn concrete_constraint_and_partial_order_refutations_keep_the_unreduced_witness() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let world = count(&[infinite("always holds(x.v <= 0)")]);
    let atoms = || vec![atom(|v| Some(v <= 0))];
    let plain = run(&world, Some(0), atoms(), Reductions::default());
    let expected = violation(&plain);
    assert_eq!(expected.prefix.len(), 1);
    assert_eq!(
        world
            .positions(expected)
            .last()
            .map(|state| value(state, "a")),
        Some(1)
    );
    for selection in [constraint("Low"), partial_order()] {
        let outcome = run(&world, Some(0), atoms(), selection);
        assert_eq!(
            violation(&outcome),
            expected,
            "a concrete path must not be rebuilt"
        );
        let record = world.settle_clause(0, atoms(), outcome, &mut output_owner);
        assert!(matches!(
            record.value().native_value(),
            TerminalValue::Refuted
        ));
        assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
        assert_eq!(record.counterexample(), Some(expected));
    }
}

/// FR-161-AC-5: AC-4's already-concrete POR and constraint counterexamples
/// fit exactly inside their exploration transition budget: emitting the
/// witness adds no transition edge, and one transition fewer stops the run.
#[trace("TC-586", "FR-161-AC-5")]
#[test]
fn emitting_constrained_and_por_witnesses_adds_no_transition_charge() {
    let world = count(&[infinite("always holds(x.v <= 0)")]);
    let atoms = || vec![atom(|v| Some(v <= 0))];
    for selection in [constraint("Low"), partial_order()] {
        let unrestricted = world
            .run(
                Some(0),
                atoms(),
                selection.clone(),
                None,
                ModelCheckLimits::default(),
            )
            .expect("the concrete reduction run refutes");
        let expected = violation(&unrestricted);
        let ModelCheckOutcome::Violated { stats, .. } = &unrestricted else {
            unreachable!("a violation");
        };
        let transition_budget = usize::try_from(stats.product_edges).expect("small");
        let with_budget = |max_transitions| {
            let mut limits = ModelCheckLimits::default();
            limits.limits.max_transitions = max_transitions;
            world.run(Some(0), atoms(), selection.clone(), None, limits)
        };
        let bounded =
            with_budget(transition_budget).expect("the exact transition budget admits the witness");
        assert_eq!(violation(&bounded), expected, "the witness is unchanged");
        assert_eq!(
            bounded.stats().product_edges,
            u64::try_from(transition_budget).expect("small"),
            "witness emission adds no transition edges"
        );
        let one_short =
            with_budget(transition_budget - 1).expect("the transition limit is a typed outcome");
        assert!(matches!(
            one_short,
            ModelCheckOutcome::Stopped {
                stop,
                ..
            } if stop.setting == Some(ModelCheckLimit::MaxTransitions.setting())
        ));
    }
}

fn settled(outcome: &ModelCheckOutcome) -> ReductionCause {
    match outcome {
        ModelCheckOutcome::Reduction { cause, stats } => {
            assert_eq!(*stats, RunStats::default(), "settled before any expansion");
            cause.clone()
        }
        other => panic!("expected a reduction cause, got {other:?}"),
    }
}

fn violation(outcome: &ModelCheckOutcome) -> &fsl_replay::TemporalCounterexample {
    match outcome {
        ModelCheckOutcome::Violated { counterexample, .. } => counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
}

/// The values of `a`, `b` and `c` at each position of the counterexample,
/// read by re-executing it.
fn path(world: &World, outcome: &ModelCheckOutcome) -> Vec<(i64, i64, i64)> {
    world
        .positions(violation(outcome))
        .iter()
        .map(values)
        .collect()
}

/// The receiver key of each step of the counterexample.
fn receivers(world: &World, outcome: &ModelCheckOutcome) -> Vec<String> {
    let states = world.positions(violation(outcome));
    states
        .windows(2)
        .map(|pair| {
            KEYS.into_iter()
                .find(|key| value(&pair[0], key) != value(&pair[1], key))
                .expect("a step changes its receiver")
                .to_owned()
        })
        .collect()
}

/// FR-151-AC-1: over the annotated §7.1 subject, `[[a, b, c]]` admits with
/// generators `(a b)` and `(a b c)`, and the claim's `over` parameter gives
/// one instance, bound to `a`, orbit `[a, b, c]`, under the class `[b, c]`.
#[trace("TC-567", "FR-151-AC-1")]
#[test]
fn a_full_class_admits_with_its_generators_and_one_instance() {
    let world = cycle(true, &[[0, 0, 0]], &[infinite("always holds(x.v <= 2)")]);
    let system = world.system();
    let declared = symmetry(&[&["c", "a", "b"]]);
    let group = admit(&system, &declared.symmetry).expect("the declaration admits");
    assert_eq!(group.classes, [class(&counters(), &["a", "b", "c"])]);
    let cycle = Permutation::of(
        &counters(),
        [("a", "b"), ("b", "c"), ("c", "a")].map(|(from, to)| (from.to_owned(), to.to_owned())),
    );
    assert_eq!(
        generators(&group),
        [(counters(), swap("a", "b")), (counters(), cycle)]
    );
    let bindings = system
        .instances(
            &world.clause(0).over().1,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the clause has instances");
    let instances = instance_groups(Some(&bindings), &group);
    assert_eq!(instances.len(), 1);
    let instance = &instances[0];
    assert_eq!(
        instance
            .representative
            .as_ref()
            .map(|binding| binding.key.as_str()),
        Some("a")
    );
    assert_eq!(instance.orbit, keys(&["a", "b", "c"]));
    assert_eq!(instance.group.classes, [class(&counters(), &["b", "c"])]);
    assert!(matches!(
        run(&world, Some(0), vec![atom(|v| Some(v <= 2))], declared),
        ModelCheckOutcome::HoldsReduced { .. }
    ));
}

/// FR-151-AC-5 with FSpec FR-361-AC-10 (arch Q9): the instance an orbit is
/// run for is its first member in the canonical instance order, so a
/// refutation is bound to the first refuted instance in that order. Over the
/// universe list `[c, b, a]`, the orbit `[a, b, c]` is bound to `c`, not to
/// its least key `a`.
#[trace("TC-567", "FR-151-AC-5", "FSpec-FR-361-AC-10")]
#[test]
fn an_orbit_is_bound_to_its_first_member_in_instance_order() {
    let world = cycle(true, &[[0, 0, 0]], &[infinite("always holds(x.v <= 2)")]);
    let system = world.system();
    let declared = symmetry(&[&["a", "b", "c"]]);
    let group = admit(&system, &declared.symmetry).expect("the declaration admits");
    let mut bindings = system
        .instances(
            &world.clause(0).over().1,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the clause has instances");
    bindings.reverse();
    let instances = instance_groups(Some(&bindings), &group);
    let [instance] = instances.as_slice() else {
        panic!("one orbit: {}", instances.len());
    };
    assert_eq!(
        instance
            .representative
            .as_ref()
            .map(|binding| binding.key.as_str()),
        Some("c")
    );
    assert_eq!(instance.orbit, keys(&["a", "b", "c"]));
}

/// FR-151-AC-2: each malformed declaration refuses `invalid_runtime_input`/
/// `invalid-value` before any state is expanded, naming the unannotated
/// population, the key `d` outside the universe, the key `b` in two
/// classes, and a population with no universe.
#[trace("TC-567", "FR-151-AC-2")]
#[test]
fn malformed_declarations_refuse_before_any_expansion() {
    let refusal = |world: &World, reductions: Reductions| match world.run(
        None,
        Vec::new(),
        reductions,
        None,
        ModelCheckLimits::default(),
    ) {
        Err(ModelCheckRefusal::Symmetry(refusal)) => refusal,
        other => panic!("expected a symmetry refusal, got {other:?}"),
    };
    let plain = cycle(false, &[[0, 0, 0]], &[]);
    let annotated = cycle(true, &[[0, 0, 0]], &[]);
    let refused = refusal(&plain, symmetry(&[&["a", "b", "c"]]));
    assert_eq!(
        refused,
        SymmetryRefusal::NotSymmetric {
            declaration: 0,
            population: counters()
        }
    );
    assert_eq!(
        refused.code(),
        fsl_foundation::diagnostic::Code::InvalidRuntimeInput
    );
    assert_eq!(refused.cause(), "invalid-value");
    assert_eq!(
        refusal(&annotated, symmetry(&[&["a", "b", "d"]])),
        SymmetryRefusal::UnknownKey {
            declaration: 0,
            key: "d".to_owned()
        }
    );
    assert_eq!(
        refusal(&annotated, symmetry(&[&["a", "b"], &["b", "c"]])),
        SymmetryRefusal::RepeatedKey {
            declaration: 0,
            key: "b".to_owned()
        }
    );
    // Two declarations for one population whose classes share `a`.
    let overlapping = Reductions {
        symmetry: vec![
            SymmetryDeclaration {
                population: counters(),
                classes: vec![keys(&["a", "b"])],
            },
            SymmetryDeclaration {
                population: counters(),
                classes: vec![keys(&["a", "c"])],
            },
        ],
        ..Reductions::default()
    };
    assert_eq!(
        refusal(&annotated, overlapping),
        SymmetryRefusal::RepeatedKey {
            declaration: 1,
            key: "a".to_owned()
        }
    );
    let spare = Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: spares(),
            classes: vec![keys(&["s", "t"])],
        }],
        ..Reductions::default()
    };
    assert_eq!(
        refusal(&annotated, spare),
        SymmetryRefusal::NoUniverse {
            declaration: 0,
            population: spares()
        }
    );
}

/// FR-151-AC-3: with `a` at 1 and `b`, `c` at 0, `[[a, b, c]]` settles
/// `SymmetryBroken{counters, InitialStatesNotClosed{0, (a b)}}` with no
/// state expanded; `[[a], [b, c]]` admits, fixing `a`, and the claim gives
/// two instances: `a` under `{id, (b c)}` and `b`, orbit `[b, c]`, under the
/// trivial group.
#[trace("TC-568", "FR-151-AC-3")]
#[test]
fn an_unclosed_initial_state_breaks_symmetry_and_a_finer_class_admits() {
    let world = cycle(true, &[[1, 0, 0]], &[infinite("always holds(x.v <= 2)")]);
    let holds = || vec![atom(|v| Some(v <= 2))];
    assert_eq!(
        settled(&run(
            &world,
            Some(0),
            holds(),
            symmetry(&[&["a", "b", "c"]])
        )),
        ReductionCause::SymmetryBroken {
            population: counters(),
            cause: SymmetryBrokenCause::InitialStatesNotClosed {
                initial: 0,
                generator: swap("a", "b"),
            },
        }
    );
    let finer = symmetry(&[&["a"], &["b", "c"]]);
    let system = world.system();
    let group = admit(&system, &finer.symmetry).expect("the declaration admits");
    assert_eq!(group.classes, [class(&counters(), &["b", "c"])]);
    let bindings = system
        .instances(
            &world.clause(0).over().1,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the clause has instances");
    let instances: Vec<_> = instance_groups(Some(&bindings), &group)
        .into_iter()
        .map(|instance| {
            (
                instance.representative.map(|binding| binding.key),
                instance.orbit,
                instance.group.classes,
            )
        })
        .collect();
    assert_eq!(
        instances,
        [
            (
                Some("a".to_owned()),
                keys(&["a"]),
                vec![class(&counters(), &["b", "c"])]
            ),
            (Some("b".to_owned()), keys(&["b", "c"]), Vec::new()),
        ]
    );
    assert!(matches!(
        run(&world, Some(0), holds(), finer),
        ModelCheckOutcome::HoldsReduced { .. }
    ));
}

/// FR-151-AC-4: the initial states `(0,0,0)` and `(1,0,0)` are not closed
/// under `[[a, b, c]]`, since `(a b)` maps the second to `(0,1,0)`; adding
/// `(0,1,0)` and `(0,0,1)` closes the set and the declaration admits.
#[trace("TC-568", "FR-151-AC-4")]
#[test]
fn a_set_of_initial_states_admits_once_it_is_closed() {
    let open = cycle(true, &[[0, 0, 0], [1, 0, 0]], &[]);
    assert_eq!(
        settled(&run(&open, None, Vec::new(), symmetry(&[&["a", "b", "c"]]))),
        ReductionCause::SymmetryBroken {
            population: counters(),
            cause: SymmetryBrokenCause::InitialStatesNotClosed {
                initial: 1,
                generator: swap("a", "b"),
            },
        }
    );
    let closed = cycle(true, &[[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]], &[]);
    assert!(matches!(
        run(&closed, None, Vec::new(), symmetry(&[&["a", "b", "c"]])),
        ModelCheckOutcome::HoldsReduced { .. }
    ));
}

fn group(classes: &[&[&str]]) -> SymmetryGroup {
    SymmetryGroup {
        classes: classes
            .iter()
            .map(|members| class(&counters(), members))
            .collect(),
    }
}

/// FR-152-AC-1: under the class `[b, c]`, `(0,1,0)` canonicalises to
/// `(0,0,1)` with `(b c)` and `(0,0,1)` to itself with the identity; under
/// `[a, b, c]`, `(2,0,1)` canonicalises to `(0,1,2)`.
#[trace("TC-569", "FR-152-AC-1")]
#[test]
fn the_sort_canonicaliser_orders_each_class_by_its_objects() {
    let world = cycle(true, &[[0, 1, 0], [0, 0, 1], [2, 0, 1]], &[]);
    let system = world.system();
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    let stabiliser = group(&[&["b", "c"]]);
    let (canonical, permutation) = system
        .canonicalise(
            &initial[0],
            &stabiliser,
            TestRoot::new().bounds(),
            TestRoot::new().exec().builder(),
        )
        .expect("canonicalised");
    assert_eq!(values(&canonical), (0, 0, 1));
    assert_eq!(permutation, swap("b", "c"));
    let (canonical, permutation) = system
        .canonicalise(
            &initial[1],
            &stabiliser,
            TestRoot::new().bounds(),
            TestRoot::new().exec().builder(),
        )
        .expect("canonicalised");
    assert_eq!(values(&canonical), (0, 0, 1));
    assert!(permutation.is_identity());
    let (canonical, _) = system
        .canonicalise(
            &initial[2],
            &group(&[&["a", "b", "c"]]),
            TestRoot::new().bounds(),
            TestRoot::new().exec().builder(),
        )
        .expect("canonicalised");
    assert_eq!(values(&canonical), (0, 1, 2));
}

/// Every state of the §7.1 subject, all 27 value triples.
fn every_state(system: &ModelSystem<'_>) -> Vec<ModelSimState> {
    let mut seen = BTreeMap::new();
    let mut frontier = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    while let Some(state) = frontier.pop() {
        let key = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .expect("encodes")
            .0;
        if seen.contains_key(&key) {
            continue;
        }
        let expansion = system
            .successors(&state, &mut TestRoot::new().exec())
            .expect("expands");
        frontier.extend(expansion.successors.into_iter().map(|(_, next)| next));
        seen.insert(key, state);
    }
    seen.into_values().collect()
}

/// FR-152-AC-2: the §7.1 subject under `[[a, b, c]]` stores 10 model
/// states, one per multiset of three versions, and under the stabiliser of
/// `a` 18. Of the 27 reachable states, every one canonicalises to a form
/// that is the image of the state under the returned permutation and is its
/// own canonical form, and the forms number 10 and 18.
#[trace("TC-569", "FR-152-AC-2")]
#[test]
fn canonical_forms_coalesce_the_orbits_of_reachable_states() {
    let world = cycle(true, &[[0, 0, 0]], &[infinite("always holds(x.v <= 2)")]);
    let system = world.system();
    let states = every_state(&system);
    assert_eq!(states.len(), 27);
    for (classes, orbits) in [
        (group(&[&["a", "b", "c"]]), 10),
        (group(&[&["b", "c"]]), 18),
    ] {
        let mut forms = BTreeSet::new();
        for state in &states {
            let (canonical, permutation) = system
                .canonicalise(
                    state,
                    &classes,
                    TestRoot::new().bounds(),
                    TestRoot::new().exec().builder(),
                )
                .expect("canonical");
            let key = system
                .state_key(
                    &canonical,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &TestRoot::new().exec(),
                )
                .expect("encodes")
                .0;
            let image = system
                .permute(
                    state,
                    &permutation,
                    TestRoot::new().bounds(),
                    TestRoot::new().exec().builder(),
                )
                .expect("permuted");
            assert_eq!(
                system
                    .state_key(
                        &image,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &TestRoot::new().exec()
                    )
                    .expect("encodes")
                    .0,
                key
            );
            let (again, identity) = system
                .canonicalise(
                    &canonical,
                    &classes,
                    TestRoot::new().bounds(),
                    TestRoot::new().exec().builder(),
                )
                .expect("canonical");
            assert_eq!(
                system
                    .state_key(
                        &again,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &TestRoot::new().exec()
                    )
                    .expect("encodes")
                    .0,
                key
            );
            assert!(identity.is_identity());
            forms.insert(key);
        }
        assert_eq!(forms.len(), orbits);
    }
    let full = run(&world, None, Vec::new(), symmetry(&[&["a", "b", "c"]]));
    assert_eq!(full.stats().product_states, 10);
    let stabiliser = run(
        &world,
        Some(0),
        vec![atom(|v| Some(v <= 2))],
        symmetry(&[&["a", "b", "c"]]),
    );
    assert_eq!(stabiliser.stats().product_states, 18);
}

/// FR-152-AC-3: over `v: Int[0, 1]` and `link: Counter?`, the states `{a:
/// (0, ->b), b: (0, ->a), c: (0, none)}` and `{a: (0, none), b: (0, ->c), c:
/// (0, ->b)}` lie in one orbit; each canonicalises to a member of it, the
/// image of the state under its permutation. Over the 24 states with one
/// linked pair, each orbit has at least one canonical form and at most two.
#[trace("TC-569", "FR-152-AC-3")]
#[test]
fn objects_with_equal_sort_keys_canonicalise_into_their_orbit() {
    let shape = Shape {
        symmetric: true,
        max: 1,
        link: true,
    };
    // Every state of one linked pair and one unlinked counter.
    let mut starts = Vec::new();
    for unlinked in KEYS {
        let pair: Vec<&str> = KEYS.into_iter().filter(|key| *key != unlinked).collect();
        for bits in 0..8_i64 {
            let objects: Vec<(&str, serde_json::Value)> = KEYS
                .into_iter()
                .enumerate()
                .map(|(index, key)| {
                    let bit = (bits >> index) & 1;
                    let target = if key == unlinked {
                        None
                    } else {
                        pair.iter().copied().find(|other| *other != key)
                    };
                    (key, linked(bit, target))
                })
                .collect();
            starts.push(objects);
        }
    }
    let world = World::new(shape, "", &[], &starts, &KEYS);
    let system = world.system();
    let states = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    let full = group(&[&["a", "b", "c"]]);
    let key = |state: &ModelSimState| {
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .expect("encodes")
            .0
    };
    // The starts run over the unlinked key, then the eight value triples.
    let first = &states[16]; // c unlinked, all at 0: a->b, b->a.
    let second = &states[0]; // a unlinked, all at 0: b->c, c->b.
    let orbit_of = |state: &ModelSimState| -> BTreeSet<Vec<u8>> {
        let mut permutations = vec![Permutation::identity()];
        for _ in 0..3 {
            let mut next = permutations.clone();
            for (_, generator) in generators(&full) {
                for permutation in &permutations {
                    next.push(generator.compose(permutation));
                }
            }
            permutations = next;
        }
        permutations
            .iter()
            .map(|permutation| {
                key(&system
                    .permute(
                        state,
                        permutation,
                        TestRoot::new().bounds(),
                        TestRoot::new().exec().builder(),
                    )
                    .expect("permuted"))
            })
            .collect()
    };
    let orbit = orbit_of(first);
    assert!(
        orbit.contains(&key(second)),
        "the two states share an orbit"
    );
    for state in [first, second] {
        let (canonical, permutation) = system
            .canonicalise(
                state,
                &full,
                TestRoot::new().bounds(),
                TestRoot::new().exec().builder(),
            )
            .expect("canonical");
        assert!(orbit.contains(&key(&canonical)));
        assert_eq!(
            key(&system
                .permute(
                    state,
                    &permutation,
                    TestRoot::new().bounds(),
                    TestRoot::new().exec().builder()
                )
                .expect("permuted")),
            key(&canonical)
        );
    }
    let mut forms: BTreeMap<Vec<u8>, BTreeSet<Vec<u8>>> = BTreeMap::new();
    for state in &states {
        let representative = orbit_of(state).into_iter().next().expect("an orbit");
        let (canonical, _) = system
            .canonicalise(
                state,
                &full,
                TestRoot::new().bounds(),
                TestRoot::new().exec().builder(),
            )
            .expect("canonical");
        forms
            .entry(representative)
            .or_default()
            .insert(key(&canonical));
    }
    assert_eq!(
        forms.len(),
        6,
        "one orbit per unlinked value and pair multiset"
    );
    assert!(forms.values().all(|stored| (1..=2).contains(&stored.len())));
}

/// FR-152-AC-4: canonicalising one state twice gives byte-equal state keys
/// and equal permutations; the trivial group returns the state and the
/// identity.
#[trace("TC-569", "FR-152-AC-4")]
#[test]
fn canonicalisation_is_a_function_of_the_state_and_the_group() {
    let world = cycle(true, &[[2, 0, 1]], &[]);
    let system = world.system();
    let state = &system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0];
    let full = group(&[&["a", "b", "c"]]);
    let (once, first) = system
        .canonicalise(
            state,
            &full,
            TestRoot::new().bounds(),
            TestRoot::new().exec().builder(),
        )
        .expect("canonical");
    let (twice, second) = system
        .canonicalise(
            state,
            &full,
            TestRoot::new().bounds(),
            TestRoot::new().exec().builder(),
        )
        .expect("canonical");
    assert_eq!(
        system
            .state_key(
                &once,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec()
            )
            .expect("encodes")
            .0,
        system
            .state_key(
                &twice,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec()
            )
            .expect("encodes")
            .0
    );
    assert_eq!(first, second);
    let (same, identity) = system
        .canonicalise(
            state,
            &SymmetryGroup::default(),
            TestRoot::new().bounds(),
            TestRoot::new().exec().builder(),
        )
        .expect("canonical");
    assert_eq!(
        system
            .state_key(
                &same,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec()
            )
            .expect("encodes")
            .0,
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec()
            )
            .expect("encodes")
            .0
    );
    assert!(identity.is_identity());
}

/// FR-158-AC-1 and the safety and deadlock-freedom rows of FR-158-AC-2,
/// over §7.3 with constraint `Low`: `always holds(x.v <= 1)` is violated at
/// the boundary state `(2,0,0)` with prefix `bump(a), bump(a)`, as
/// unconstrained; `always holds(x.v <= 2)` stores 20 states, 12 of them
/// boundary states, so 8 expanded, and settles `ConstraintReached{12}`
/// where the unconstrained run is violated at `(3,0,0)`; the
/// deadlock-freedom item settles `ConstraintReached{12}` where the
/// unconstrained run finds the deadlock `(3,3,3)` after nine steps.
#[trace("TC-580", "FR-158-AC-1")]
#[test]
fn a_constraint_reports_real_violations_and_never_proves_past_its_boundary() {
    let world = count(&[
        infinite("always holds(x.v <= 1)"),
        infinite("always holds(x.v <= 2)"),
    ]);
    let low = || vec![atom(|v| Some(v <= 1))];
    let two = || vec![atom(|v| Some(v <= 2))];
    for reductions in [constraint("Low"), Reductions::default()] {
        let outcome = run(&world, Some(0), low(), reductions);
        assert_eq!(path(&world, &outcome), [(0, 0, 0), (1, 0, 0), (2, 0, 0)]);
        assert_eq!(receivers(&world, &outcome), ["a", "a"]);
        assert_eq!(violation(&outcome).kind, CounterexampleKind::Formula);
    }
    let outcome = run(&world, Some(1), two(), constraint("Low"));
    assert_eq!(outcome.stats().product_states, 20);
    assert!(matches!(
        outcome,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::ConstraintReached {
                boundary_states: 12
            },
            stats: RunStats {
                product_states: 20,
                ..
            },
        }
    ));
    let unconstrained = run(&world, Some(1), two(), Reductions::default());
    assert_eq!(path(&world, &unconstrained).last(), Some(&(3, 0, 0)));
    let deadlock = run(&world, None, Vec::new(), constraint("Low"));
    assert!(matches!(
        deadlock,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::ConstraintReached {
                boundary_states: 12
            },
            ..
        }
    ));
    let unconstrained = run(&world, None, Vec::new(), Reductions::default());
    assert_eq!(violation(&unconstrained).kind, CounterexampleKind::Deadlock);
    assert_eq!(violation(&unconstrained).prefix.len(), 9);
    assert_eq!(path(&world, &unconstrained).last(), Some(&(3, 3, 3)));
}

/// FR-128's read order at one position: an authored clause's letter is read
/// before a state constraint. With the atom and the constraint `Odd` both
/// undefined at `v = 2`, the engine reports the atom, the payload at the atom
/// reproduces, and the payload at `Odd` settles `inconclusive`,
/// `ReplayParity`.
#[trace("TC-539")]
#[test]
fn an_authored_clauses_letter_is_read_before_a_state_constraint() {
    let world = count(&[infinite("always holds(odd_value(x.v))")]);
    let undefined_at_two = || vec![atom(|v| (v != 2).then_some(true))];
    let outcome = run(&world, Some(0), undefined_at_two(), constraint("Odd"));
    let payload = violation(&outcome);
    let CounterexampleKind::UndefinedEvaluation(claimed) = &payload.kind else {
        panic!("expected an undefined evaluation: {outcome:?}");
    };
    assert!(matches!(claimed.site.locus, UndefinedLocus::Atom(_)));
    assert_eq!(claimed.site.position, 2);
    assert!(matches!(world.replay_clause(0, payload.fixture_copy()),
        ModelTraceObservation::Reproduced { value: ModelTraceValue::Undefined(actual), trace_position }
            if actual == *claimed && trace_position == payload.trace_position()));
    let mut at_constraint = payload.fixture_copy();
    let mut constrained = claimed
        .copy_within(fixture_bounds(), fixture_storage())
        .expect("the original undefined reading fits");
    constrained.site.locus = UndefinedLocus::Constraint("Odd".to_owned());
    at_constraint.kind = CounterexampleKind::UndefinedEvaluation(constrained);
    assert!(matches!(
        world.replay_clause(0, at_constraint),
        ModelTraceObservation::Inconclusive(fsl_replay::DisagreementCause::Verdicts { .. })
    ));
}

/// FR-158-AC-3: a constraint undefined at `v = 2` settles the item violated
/// with `UndefinedEvaluation` at `(2,0,0)`, whose prefix re-executes, and
/// the deadlock-freedom item's such counterexample reproduces through
/// FR-128's `replay_model_trace`; a
/// constraint name the package does not declare refuses
/// `invalid_runtime_input`/`invalid-value` naming it; a constraint false at
/// the initial state stores that one boundary state; with no universe, the
/// constrained run still requires a bound.
#[trace("TC-581", "FR-158-AC-3")]
#[test]
fn undefined_absent_and_initially_false_constraints_and_bounds() {
    let world = count_with_started_constraint(&[infinite("always holds(x.v <= 3)")]);
    let wide = || vec![atom(|v| Some(v <= 3))];
    let outcome = run(&world, Some(0), wide(), constraint("Odd"));
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &violation(&outcome).kind else {
        panic!("expected an undefined evaluation: {outcome:?}");
    };
    assert_eq!(
        evaluation.site.locus,
        UndefinedLocus::Constraint("Odd".to_owned())
    );
    assert_eq!(
        evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    assert_eq!(path(&world, &outcome), [(0, 0, 0), (1, 0, 0), (2, 0, 0)]);
    let last = world
        .positions(violation(&outcome))
        .pop()
        .expect("a last state");
    assert_eq!(
        world
            .system()
            .state_key(
                &last,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec()
            )
            .expect("encodes")
            .1,
        evaluation.site.state_key
    );
    // The deadlock-freedom item's refutation by the undefined constraint
    // replays through FR-128, which re-evaluates the constraint.
    let deadlock = run(&world, None, Vec::new(), constraint("Odd"));
    let counterexample = violation(&deadlock);
    let CounterexampleKind::UndefinedEvaluation(claimed) = &counterexample.kind else {
        panic!("expected an undefined evaluation: {deadlock:?}");
    };
    assert_eq!(
        claimed.site.locus,
        UndefinedLocus::Constraint("Odd".to_owned())
    );
    assert!(matches!(world.replay(counterexample.fixture_copy()),
        ModelTraceObservation::Reproduced { value: ModelTraceValue::Undefined(actual), trace_position }
            if actual == *claimed && trace_position == counterexample.trace_position()));
    match world.run(
        Some(0),
        wide(),
        constraint("Absent"),
        None,
        ModelCheckLimits::default(),
    ) {
        Err(ModelCheckRefusal::UnknownConstraint { name }) => assert_eq!(name, "Absent"),
        other => panic!("expected a constraint refusal, got {other:?}"),
    }
    let started = run(&world, Some(0), wide(), constraint("Started"));
    assert_eq!(started.stats().product_states, 1);
    assert!(matches!(
        started,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::ConstraintReached { boundary_states: 1 },
            ..
        }
    ));
    let mut unbounded = count(&[infinite("always holds(x.v <= 3)")]);
    unbounded.extra.keys = None;
    assert!(matches!(
        unbounded.run(
            Some(0),
            wide(),
            constraint("Low"),
            None,
            ModelCheckLimits::default()
        ),
        Err(ModelCheckRefusal::RequiresBound(_))
    ));
}

/// Partial TC-581 coverage: repeating the constrained run gives equal
/// outcomes and the literal boundary and state counts. The analyzer test
/// separately checks one claim with independent constrained/unconstrained
/// results; explicit request identity and terminal method fields are absent.
#[trace("TC-581")]
#[test]
fn a_constrained_run_is_deterministic() {
    let world = count(&[infinite("always holds(x.v <= 2)")]);
    let first = run(
        &world,
        Some(0),
        vec![atom(|v| Some(v <= 2))],
        constraint("Low"),
    );
    let second = run(
        &world,
        Some(0),
        vec![atom(|v| Some(v <= 2))],
        constraint("Low"),
    );
    assert!(matches!(
        first,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::ConstraintReached {
                boundary_states: 12
            },
            stats: RunStats {
                product_states: 20,
                ..
            },
        }
    ));
    assert!(matches!(
        second,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::ConstraintReached {
                boundary_states: 12
            },
            stats: RunStats {
                product_states: 20,
                ..
            },
        }
    ));
    assert!(matches!(
        first,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::ConstraintReached {
                boundary_states: 12
            },
            stats: RunStats {
                product_states: 20,
                ..
            },
        }
    ));
}

/// Partial TC-581 coverage: a constraint does not alter the full obligation
/// identity, including the model subject that owns it. It remains a request
/// selection; AC-4 stays open for the terminal method and boundary count.
#[trace("TC-581")]
#[test]
fn a_constraint_preserves_full_model_obligation_identity() {
    let world = count(&[infinite("always holds(x.v <= 3)")]);
    let subject = world.subject();
    let context =
        SubjectContext::new(&subject, &TestRoot::new().exec()).expect("the package emits");
    let [clause] = world.package.checked().temporal_clauses() else {
        panic!("one declared clause");
    };
    let written = |reductions: Reductions| {
        let mut request = ModelRequest::reduced(reductions);
        let index = context
            .author_clause(&mut request, clause)
            .expect("the clause has a record");
        let obligation = request.obligation(index).expect("written").clone();
        let selected = request.items()[index.get()].reductions().to_vec();
        (obligation, selected)
    };

    let (plain, plain_selection) = written(Reductions::default());
    let (constrained, constrained_selection) = written(constraint("Low"));
    assert_eq!(
        plain.subject, constrained.subject,
        "the owning model subject is equal"
    );
    assert_eq!(
        plain.kind, constrained.kind,
        "the claim occurrence is equal"
    );
    assert_eq!(
        plain, constrained,
        "the constraint is a method selection, outside the full obligation identity"
    );
    assert!(plain_selection.is_empty());
    assert_eq!(constrained_selection, [ReductionKind::StateConstraint]);
}

/// Partial TC-581 coverage: repeating the AC-1 run produces equal outcomes,
/// paths and product-state counts. This engine API does not expose the
/// number of boundary states for a violated outcome.
#[trace("TC-581", "FR-158-AC-1", "FR-158-AC-4")]
#[test]
fn two_ac1_runs_have_equal_outcomes_and_counterexample_paths() {
    let world = count(&[infinite("always holds(x.v <= 1)")]);
    let check = |reductions| run(&world, Some(0), vec![atom(|v| Some(v <= 1))], reductions);
    let plain = check(Reductions::default());
    let first = check(constraint("Low"));
    let second = check(constraint("Low"));

    // The safety violation decides the run at its first boundary state.
    // Exhausting the constrained graph instead is covered by the <= 2 claim.
    assert_eq!(violation(&plain).kind, CounterexampleKind::Formula);
    for outcome in [&first, &second] {
        assert_eq!(violation(outcome), violation(&plain));
        assert_eq!(path(&world, outcome), [(0, 0, 0), (1, 0, 0), (2, 0, 0)]);
        assert_eq!(receivers(&world, outcome), ["a", "a"]);
        let stats = outcome.stats();
        assert_eq!((stats.product_states, stats.product_edges), (5, 4));
    }
    assert_eq!(first.stats(), second.stats());
}

/// FR-159-AC-1: over the annotated §7.2-style counters, `always[0,2]
/// holds(x.v = 0)` (TP-2) and `always (holds(x.v = 0) implies
/// eventually[0,2] holds(x.v = 1))` (TP-3 with an interval) with
/// partial-order reduction settle `ReductionNotPreserving` before any
/// expansion; under symmetry both are admitted and decided.
#[trace("TC-582", "FR-159-AC-1")]
#[test]
fn position_counting_forms_refuse_partial_order_reduction() {
    let bounded = cycle(
        true,
        &[[0, 0, 0]],
        &[Clause {
            profile: BOUNDED,
            formula: "always[0,2] holds(x.v = 0)",
        }],
    );
    let interval = cycle(
        true,
        &[[0, 0, 0]],
        &[infinite(
            "always (holds(x.v = 0) implies eventually[0,2] holds(x.v = 1))",
        )],
    );
    let zero = || vec![atom(|v| Some(v == 0))];
    let both = || vec![atom(|v| Some(v == 0)), atom(|v| Some(v == 1))];
    assert_eq!(
        settled(&run(&bounded, Some(0), zero(), partial_order())),
        ReductionCause::NotPreserving {
            reduction: ReductionKind::PartialOrder,
            form: PropertyForm::BoundedMltl,
        }
    );
    assert_eq!(
        settled(&run(&interval, Some(0), both(), partial_order())),
        ReductionCause::NotPreserving {
            reduction: ReductionKind::PartialOrder,
            form: PropertyForm::Safety,
        }
    );
    // Symmetry preserves both forms. `bump` moves `x.v` off 0 and other
    // receivers' bumps can starve `x`, so both clauses are violated.
    for (world, atoms) in [(&bounded, zero()), (&interval, both())] {
        let outcome = run(world, Some(0), atoms, symmetry(&[&["a", "b", "c"]]));
        assert!(
            matches!(outcome, ModelCheckOutcome::Violated { .. }),
            "{outcome:?}"
        );
    }
}

/// FR-159-AC-2: the preservation table's partial-order rows, its symmetry
/// and constraint rows, and a TP-2 request selecting symmetry and
/// partial-order reduction naming partial-order reduction.
#[trace("TC-582", "FR-159-AC-2")]
#[test]
fn the_preservation_table_reads_as_adr_021_states() {
    let yes = [
        TableForm::ReachableInvariant,
        TableForm::Safety { interval: false },
        TableForm::Liveness { interval: false },
        TableForm::DeadlockFreedom,
    ];
    let no = [
        TableForm::BoundedMltl,
        TableForm::Safety { interval: true },
        TableForm::Liveness { interval: true },
        TableForm::RefinementSafety,
        TableForm::RefinementLiveness,
    ];
    for form in yes {
        assert!(preserves(ReductionKind::PartialOrder, form), "{form:?}");
    }
    for form in no {
        assert!(!preserves(ReductionKind::PartialOrder, form), "{form:?}");
    }
    for form in yes.into_iter().chain(no) {
        assert!(preserves(ReductionKind::Symmetry, form), "{form:?}");
        assert!(preserves(ReductionKind::StateConstraint, form), "{form:?}");
    }
    let both = Reductions {
        partial_order: true,
        ..symmetry(&[&["a", "b", "c"]])
    };
    assert_eq!(
        not_preserving(&both, TableForm::BoundedMltl),
        Some(ReductionKind::PartialOrder)
    );
    let world = cycle(
        true,
        &[[0, 0, 0]],
        &[Clause {
            profile: BOUNDED,
            formula: "always[0,2] holds(x.v = 0)",
        }],
    );
    assert_eq!(
        settled(&run(&world, Some(0), vec![atom(|v| Some(v == 0))], both)),
        ReductionCause::NotPreserving {
            reduction: ReductionKind::PartialOrder,
            form: PropertyForm::BoundedMltl,
        }
    );
}

/// A system with no reduction hooks.
struct Bare;

impl TransitionSystem for Bare {
    type State = u8;
    type TransitionId = String;
    type Key = String;
    type Finding = ();

    type InitialError = std::convert::Infallible;

    fn initial_iter(
        &self,
    ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_ {
        fsl_eval::simulation::Plain(std::iter::once(Ok(0)))
    }

    fn key(&self, state: &u8) -> String {
        state.to_string()
    }

    fn successors(
        &self,
        _state: &u8,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Expansion<String, u8, ()>, ExpansionFailure> {
        Ok(Expansion {
            successors: Vec::new(),
            findings: Vec::new(),
        })
    }
}

/// FR-159-AC-3's first sentence and FR-162-AC-1's second: over a system
/// whose `offered_reductions` is `NONE`, a request selecting partial-order
/// reduction, symmetry or a constraint is not offered, naming the reduction,
/// and each settles V-8 `unsupported-requested-capability`; `ModelSystem`
/// offers all three.
#[trace("TC-587", "FR-162-AC-1")]
#[test]
fn a_reduction_the_system_does_not_offer_settles_unsupported() {
    assert_eq!(Bare.offered_reductions(), OfferedReductions::NONE);
    assert_eq!(
        unoffered(&partial_order(), &Bare),
        Some(ReductionKind::PartialOrder)
    );
    assert_eq!(
        unoffered(&symmetry(&[&["a", "b"]]), &Bare),
        Some(ReductionKind::Symmetry)
    );
    assert_eq!(
        unoffered(&constraint("Low"), &Bare),
        Some(ReductionKind::StateConstraint)
    );
    let world = count(&[infinite("always holds(x.v <= 3)")]);
    let system = world.system();
    assert_eq!(unoffered(&constraint("Low"), &system), None);
    assert_eq!(unoffered(&partial_order(), &system), None);
    assert_eq!(unoffered(&symmetry(&[&["a", "b"]]), &system), None);
    for reduction in [
        ReductionKind::Symmetry,
        ReductionKind::PartialOrder,
        ReductionKind::StateConstraint,
    ] {
        let outcome = ModelCheckOutcome::Reduction {
            cause: ReductionCause::Unsupported { reduction },
            stats: RunStats::default(),
        };
        let record = settle(&world, outcome);
        assert!(
            matches!(record.value(), TerminalValue::Unsupported(UnavailabilityCause::UnsupportedReduction { reduction: actual }) if *actual == reduction)
        );
        assert_eq!(record.label(), ResultLabel::Unsupported);
        assert_eq!(record.value().category(), Category::Unsupported);
    }
}

/// FR-162-AC-1's `ModelSystem` hooks and simulation: it offers all three
/// reductions, each hook answers `Some`, and `explore_model` over the
/// annotated §7.1 subject stores all 27 states, as it does unannotated.
#[trace("TC-587", "FR-162-AC-1")]
#[test]
fn model_hooks_answer_and_simulation_stays_unreduced() {
    let world = count(&[]);
    let system = world.system();
    let offered = system.offered_reductions();
    assert!(offered.symmetry && offered.partial_order && offered.constraint);
    let state = &system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0];
    let successors = system
        .successors(state, &mut TestRoot::new().exec())
        .expect("the state expands");
    for (transition, _) in &successors.successors {
        assert!(matches!(
            TransitionSystem::footprint(&system, transition, &TestRoot::new().exec()),
            Some(Ok(_))
        ));
    }
    assert!(system
        .canonical(state, &group(&[&["a", "b"]]), &mut TestRoot::new().exec())
        .is_some());
    assert!(matches!(
        system.holds_constraint(state, "Low", &mut TestRoot::new().exec()),
        Some(Ok(ConstraintValue::Holds))
    ));
    assert!(matches!(
        system.holds_constraint(state, "Started", &mut TestRoot::new().exec()),
        Some(Ok(ConstraintValue::Boundary))
    ));
    for symmetric in [true, false] {
        let world = cycle(symmetric, &[[0, 0, 0]], &[]);
        let system = world.system();
        let exploration = explore_model(
            &system,
            1 << 20,
            ExplorationLimits::default(),
            || false,
            &mut TestRoot::new().exec(),
        )
        .expect("explored");
        let Outcome::Exhaustive(stats) = exploration.outcome else {
            panic!(
                "expected an exhaustive exploration: {:?}",
                exploration.outcome
            );
        };
        assert_eq!(stats.states, 27);
    }
}

/// FR-162-AC-4's limit clause: `max_states` 5 over §7.3's constrained run
/// stops `ResourceExhausted` at `MaxStates`, boundary states counted.
#[trace("TC-587", "FR-162-AC-4")]
#[test]
fn boundary_states_count_toward_max_states() {
    let world = count(&[infinite("always holds(x.v <= 2)")]);
    let limits = ModelCheckLimits {
        limits: ExplorationLimits {
            max_states: 5,
            ..ExplorationLimits::default()
        },
        ..ModelCheckLimits::default()
    };
    let outcome = world
        .run(
            Some(0),
            vec![atom(|v| Some(v <= 2))],
            constraint("Low"),
            None,
            limits,
        )
        .expect("checked");
    assert!(matches!(
        &outcome,
        ModelCheckOutcome::Stopped {
            stop,
            stats: RunStats {
                product_states: 5,
                ..
            },
        } if stop.setting == Some(ModelCheckLimit::MaxStates.setting()) && stop.bound == Some(5)
    ));
    assert_eq!(outcome.stats().product_states, 5);
}

/// FR-127's map over a reduced outcome of `world`'s subject.
fn settle(world: &World, outcome: ModelCheckOutcome) -> fsl_replay::ModelCheckRecord {
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission = crate::analyze_cli_support::output_admission_for_limits(&limits);
    settle_model_check(
        outcome,
        fsl_replay::ModelSettlementRequest {
            limits: &ModelCheckLimits::default(),
            certificate: &fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
                |subject| {
                    fsl_analyze::analyze::checked_model_subject(
                        subject,
                        &crate::route::TestRoot::new().exec(),
                    )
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
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds")
}

/// FR-160-AC-1's safety rows: §7.1's instance under `[[a, b, c]]` settles
/// `proved`, `closed-scope`, `Proved{Reduced{[Symmetry{groups: [[a, b, c]],
/// orbit: [a, b, c], stabiliser: [[b, c]]}]}, Uncertified}`, success;
/// FR-159-AC-1's TP-2 request settles `inconclusive`, `unsettled`,
/// `ReductionNotPreserving{PartialOrder, TP-2}`; FR-151-AC-3's broken
/// initial state settles `SymmetryBroken`; FR-158-AC-2's runs settle
/// `ConstraintReached{12}`.
#[test]
fn reduced_outcomes_settle_through_the_one_map() {
    let world = cycle(true, &[[0, 0, 0]], &[infinite("always holds(x.v <= 2)")]);
    let bounded = cycle(
        true,
        &[[0, 0, 0]],
        &[Clause {
            profile: BOUNDED,
            formula: "always[0,2] holds(x.v = 0)",
        }],
    );
    let outcome = run(
        &world,
        Some(0),
        vec![atom(|v| Some(v <= 2))],
        symmetry(&[&["a", "b", "c"]]),
    );
    let record = settle(&world, outcome);
    assert!(matches!(record.value(), TerminalValue::Proved {
        basis: ProofBasis::Reduced { reductions: actual },
        certification: Certification::Uncertified,
    } if actual == &vec![AppliedReduction::Symmetry {
        groups: vec![class(&counters(), &["a", "b", "c"])],
        orbit: keys(&["a", "b", "c"]),
        stabiliser: vec![class(&counters(), &["b", "c"])],
    }]));
    assert_eq!(record.label(), ResultLabel::Proved);
    assert_eq!(record.basis(), SettlementBasis::ClosedScope);
    assert_eq!(record.value().category(), Category::Success);

    let refused = run(
        &bounded,
        Some(0),
        vec![atom(|v| Some(v == 0))],
        partial_order(),
    );
    let record = settle(&bounded, refused);
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReductionNotPreserving {
            reduction: ReductionKind::PartialOrder,
            form: PropertyForm::BoundedMltl,
        })
    ));
    assert_eq!(record.label(), ResultLabel::Inconclusive);
    assert_eq!(record.basis(), SettlementBasis::Unsettled);

    let broken = cycle(true, &[[1, 0, 0]], &[]);
    let outcome = run(&broken, None, Vec::new(), symmetry(&[&["a", "b", "c"]]));
    let record = settle(&broken, outcome);
    assert!(
        matches!(record.value(), TerminalValue::Inconclusive(InconclusiveCause::SymmetryBroken {
        population, cause: SymmetryBrokenCause::InitialStatesNotClosed { initial: 0, generator },
    }) if population == &counters() && generator == &swap("a", "b"))
    );
    assert_eq!(record.value().category(), Category::Inconclusive);

    let counted = count(&[]);
    let outcome = run(&counted, None, Vec::new(), constraint("Low"));
    assert!(matches!(
        settle(&counted, outcome).value(),
        TerminalValue::Inconclusive(InconclusiveCause::ConstraintReached {
            boundary_states: 12
        })
    ));
}

/// FR-160-AC-2 (TC-584): the `Wide` constraint proves the full finite subject
/// and is named in the method; `Low` reaches boundary states at depth 2, so
/// `ConstraintReached` takes precedence over `BoundReached`.
#[trace("TC-584", "FR-160-AC-2")]
#[test]
fn a_constraint_only_proof_is_exhaustive_and_constraint_reached_wins_over_the_horizon() {
    let world = count_with_state_constraints(&[
        infinite("always holds(x.v <= 3)"),
        infinite("always holds(x.v <= 2)"),
    ]);
    let wide = world.analyze_clause(0, vec![atom(|v| Some(v <= 3))], constraint("Wide"), None);
    let wide = wide
        .model_check
        .expect("the analyze record has its model result");
    assert!(matches!(
        wide.value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Uncertified
        }
    ));
    assert_eq!(wide.method(), "explicit-state (constraint: Wide)");

    let low = world.analyze_clause(1, vec![atom(|v| Some(v <= 2))], constraint("Low"), Some(2));
    let low = low
        .model_check
        .expect("the analyze record has its model result");
    assert!(
        matches!(
            low.value(),
            TerminalValue::Inconclusive(InconclusiveCause::ConstraintReached {
                boundary_states: 3
            })
        ),
        "the boundary states at depth two take precedence over the horizon"
    );
    assert_eq!(low.method(), "explicit-state (constraint: Low)");
    assert_eq!(
        low.exploration().expect("EN-1 reports exploration").depth,
        2
    );
}

/// FR-160-AC-3's symmetry row: §7.1 under symmetry only with `max_depth` 1
/// settles `BoundReached{depth: 1}`.
#[test]
fn a_symmetry_run_to_its_horizon_settles_bound_reached() {
    let world = cycle(true, &[[0, 0, 0]], &[]);
    let outcome = world
        .run(
            None,
            Vec::new(),
            symmetry(&[&["a", "b", "c"]]),
            Some(1),
            ModelCheckLimits::default(),
        )
        .expect("checked");
    assert!(matches!(
        settle(&world, outcome).value(),
        TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 1 })
    ));
}

/// FR-160-AC-5: over the annotated §7.1 subject
/// with `[[a, b, c]]`, `always holds(6 mod (2 - x.v) >= 0)` (the division
/// written `mod`, as `crate::model_check_safety` does) for `x = a` is
/// violated with `UndefinedEvaluation`, division by zero, where `a.v = 2`;
/// its counterexample re-executes on the subject, two steps long, as the
/// unreduced run's.
#[trace("TC-588", "FR-160-AC-5")]
#[test]
fn an_undefined_evaluation_on_a_reduced_run_refutes_with_a_concrete_prefix() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let world = cycle(
        true,
        &[[0, 0, 0]],
        &[infinite("always holds(6 mod (2 - x.v) >= 0)")],
    );
    let undefined = || vec![atom(|v| (v != 2).then(|| 6 % (2 - v) >= 0))];
    let reduced = run(&world, Some(0), undefined(), symmetry(&[&["a", "b", "c"]]));
    let unreduced = run(&world, Some(0), undefined(), Reductions::default());
    for outcome in [&reduced, &unreduced] {
        let counterexample = violation(outcome);
        let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
            panic!("expected an undefined evaluation: {outcome:?}");
        };
        assert_eq!(
            evaluation.cause,
            UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
        );
        assert_eq!(counterexample.prefix.len(), 2);
        assert_eq!(
            counterexample
                .over_binding
                .as_ref()
                .map(|binding| binding.key.as_str()),
            Some("a")
        );
        let positions = world.positions(counterexample);
        assert_eq!(positions.last().map(|state| value(state, "a")), Some(2));
        assert!(
            matches!(world.replay_clause(0, counterexample.fixture_copy()),
            ModelTraceObservation::Reproduced { value: ModelTraceValue::Undefined(actual), trace_position }
                if actual == *evaluation && trace_position == counterexample.trace_position())
        );
    }
    let record = world.settle_clause(0, undefined(), reduced, &mut output_owner);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.label(), ResultLabel::Refuted);
    assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
    assert_eq!(record.method(), "explicit-state");
    let settled_witness = record
        .into_counterexample()
        .expect("refutation retains replayed witness");
    assert_eq!(settled_witness.as_ref(), violation(&unreduced));
}

/// FR-161's start and step rules on a prefix through moved keys: the
/// deadlock-freedom item of counters that stop at 2 under `[[a, b, c]]`
/// reaches its deadlock through canonical states, and the concretised
/// prefix is a path of the subject, six steps from `(0,0,0)` to
/// `(2,2,2)`, whose recorded state keys and transitions re-execute, and which
/// FR-128's `replay_model_trace` reproduces with no reduction.
#[test]
fn a_reduced_prefix_concretises_to_a_subject_path() {
    let stop = "pre Below using v on M::Counter::bump { self.v < 2 }\n\
                post Up using v on M::Counter::bump { self.v - pre(self.v) = 1 }\n";
    let world = World::new(shape(true, 2), stop, &[], &[start([0, 0, 0])], &KEYS);
    let reduced = run(&world, None, Vec::new(), symmetry(&[&["a", "b", "c"]]));
    assert_eq!(violation(&reduced).kind, CounterexampleKind::Deadlock);
    let states = path(&world, &reduced);
    assert_eq!(states.len(), 7);
    assert_eq!(states.first(), Some(&(0, 0, 0)));
    assert_eq!(states.last(), Some(&(2, 2, 2)));
    assert!(matches!(
        world.replay(violation(&reduced).fixture_copy()),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: None
        }
    ));
    let unreduced = run(&world, None, Vec::new(), Reductions::default());
    assert_eq!(violation(&unreduced).prefix.len(), 6);
    assert!(reduced.stats().product_states < unreduced.stats().product_states);
}

#[trace("FR-1097-AC-24")]
#[test]
fn ordered_reduced_witness_and_transition_stop_survive_worker_and_spill_modes() {
    let stop = "pre Below using v on M::Counter::bump { self.v < 2 }\n\
                post Up using v on M::Counter::bump { self.v - pre(self.v) = 1 }\n";
    let world = World::new(shape(true, 2), stop, &[], &[start([0, 0, 0])], &KEYS);
    let symmetric = symmetry(&[&["a", "b", "c"]]);
    let combined = Reductions {
        partial_order: true,
        ..symmetric.clone()
    };
    for (reductions, expected_states) in [(symmetric, 10), (partial_order(), 7), (combined, 7)] {
        let run = |workers, spill_memory_ceiling_bytes, max_transitions| {
            let mut limits = ModelCheckLimits::default();
            limits.limits.max_transitions = max_transitions;
            check_model(
                ModelCheckRequest {
                    fingerprint: None,
                    spill_memory_ceiling_bytes,
                    workers,
                    temporal_clock_selections: &[],
                    subject: world.subject(),
                    item: ModelCheckItem::DeadlockFreedom,
                    max_depth: None,
                    limits,
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                    reductions: reductions.clone(),
                },
                &mut TestRoot::new().exec(),
            )
            .expect("the reduction and resource settings are admitted")
        };
        let unlimited = ModelCheckLimits::default().limits.max_transitions;
        let serial = run(1, None, unlimited);
        assert_eq!(violation(&serial).prefix.len(), 6);
        assert_eq!(serial.stats().product_states, expected_states);
        if reductions.partial_order {
            assert_eq!(serial.stats().product_edges, 6);
            let (a, b, c) = path(&world, &serial)[2];
            let mut levels = [a, b, c];
            levels.sort();
            // POR alone increments its first receiver twice. With symmetry,
            // the first increment moves to the last canonical receiver and
            // the next step increments a different concrete receiver.
            let expected = if reductions.symmetry.is_empty() {
                [0, 0, 2]
            } else {
                [0, 1, 1]
            };
            assert_eq!(levels, expected);
        }
        for workers in [1, 2, 4] {
            for spill in [None, Some(64 * 1024)] {
                let actual = run(workers, spill, unlimited);
                assert_eq!(violation(&actual), violation(&serial));
                assert_eq!(actual.stats().product_states, serial.stats().product_states);
                assert_eq!(actual.stats().product_edges, serial.stats().product_edges);
                assert!(matches!(
                    world.replay(violation(&actual).fixture_copy()),
                    ModelTraceObservation::Reproduced {
                        value: ModelTraceValue::Truth(false),
                        trace_position: None
                    }
                ));

                let stopped = run(workers, spill, 5);
                assert!(matches!(
                    stopped,
                    ModelCheckOutcome::Stopped { stop, .. }
                        if stop.setting == Some(ModelCheckLimit::MaxTransitions.setting())
                            && stop.bound == Some(5)
                ));
            }
        }
    }
}

/// FR-159-AC-4 (FR-159 "Identity"): over the annotated §7.1 subject, the
/// request selecting `[[a, b, c]]`, the one selecting partial-order
/// reduction and the one selecting no reduction give one claim three
/// obligation identities; requests that differ only by the constraint
/// `Low` versus none give it one identity. Each request's item carries its
/// own request's selection, so a constrained item never stands for an
/// unconstrained one. After `ReductionNotPreserving` the outcome records no
/// exploration statistics.
#[trace("TC-583", "FR-159-AC-4")]
#[test]
fn reductions_but_the_constraint_enter_the_obligation_identity() {
    let world = cycle(true, &[[0, 0, 0]], &[infinite("always holds(x.v <= 2)")]);
    let subject = world.subject();
    let context =
        SubjectContext::new(&subject, &TestRoot::new().exec()).expect("the package emits");
    let [clause] = world.package.checked().temporal_clauses() else {
        panic!("one declared clause");
    };
    let written = |reductions: Reductions| {
        let mut request = ModelRequest::reduced(reductions);
        let index = context
            .author_clause(&mut request, clause)
            .expect("the clause has a record");
        let obligation = request.obligation(index).expect("written").clone();
        let selected = request.items()[index.get()].reductions().to_vec();
        (obligation, selected)
    };
    let (plain, unreduced) = written(Reductions::default());
    let (symmetric, by_symmetry) = written(symmetry(&[&["a", "b", "c"]]));
    let (ordered, _) = written(partial_order());
    let (constrained, by_constraint) = written(constraint("Low"));
    assert_ne!(plain, symmetric);
    assert_ne!(plain, ordered);
    assert_ne!(symmetric, ordered);
    assert_eq!(plain.subject, symmetric.subject);
    assert_eq!(plain, constrained);
    assert_eq!(symmetric, written(symmetry(&[&["a", "b", "c"]])).0);
    assert!(unreduced.is_empty());
    assert_eq!(by_symmetry, [ReductionKind::Symmetry]);
    assert_eq!(by_constraint, [ReductionKind::StateConstraint]);

    let bounded = cycle(
        true,
        &[[0, 0, 0]],
        &[Clause {
            profile: BOUNDED,
            formula: "always[0,2] holds(x.v = 0)",
        }],
    );
    let outcome = run(
        &bounded,
        Some(0),
        vec![atom(|v| Some(v == 0))],
        partial_order(),
    );
    let ModelCheckOutcome::Reduction { stats, .. } = &outcome else {
        panic!("expected a reduction cause, got {outcome:?}");
    };
    assert_eq!(*stats, RunStats::default());
}

/// FR-151-AC-5: over universe `{a, b, c, d}` with a start holding `a` and `b`
/// alone, `[[a, b], [c, d]]` admits; the `over` parameter gives one instance,
/// `a`, with orbit `[a, b]`, and `c` and `d` are excluded keys in no orbit.
#[trace("TC-3219", "FR-151-AC-5")]
#[test]
fn an_excluded_key_is_in_no_orbit() {
    let two: Vec<_> = start([0, 0, 0]).into_iter().take(2).collect();
    let world = World::new(
        shape(true, 2),
        CYCLE,
        &[infinite("always holds(x.v <= 2)")],
        &[two],
        &["a", "b", "c", "d"],
    );
    let system = world.system();
    let declared = symmetry(&[&["a", "b"], &["c", "d"]]);
    let group = admit(&system, &declared.symmetry).expect("the declaration admits");
    let over = &world.clause(0).over().1;
    let bindings = system
        .instances(over, fixture_bounds(), fixture_storage())
        .expect("the clause has instances");
    let instances = instance_groups(Some(&bindings), &group);
    let [instance] = instances.as_slice() else {
        panic!("one instance: {}", instances.len());
    };
    assert_eq!(
        instance
            .representative
            .as_ref()
            .map(|binding| binding.key.as_str()),
        Some("a")
    );
    assert_eq!(instance.orbit, keys(&["a", "b"]));
    assert_eq!(
        system
            .excluded_keys(over, fixture_bounds(), fixture_storage())
            .expect("excluded keys"),
        ["c", "d"]
    );
}

/// FR-151 "Instances": a key two populations list is one instance, of the
/// first. A class of the second population naming it still gives its other
/// admitted keys an instance, bound to one of them, never to the key that is
/// no instance of that population.
#[trace("TC-3219", "FR-151-AC-5")]
#[test]
fn a_class_whose_least_key_is_bound_elsewhere_keeps_its_other_instances() {
    let bound = |population, key: &str| ModelInstance {
        population,
        key: key.to_owned(),
    };
    let bindings = [bound(counters(), "a"), bound(spares(), "b")];
    let group = fsl_eval::simulation::SymmetryGroup {
        classes: vec![class(&spares(), &["a", "b"])],
    };
    let listed: Vec<_> = instance_groups(Some(&bindings), &group)
        .into_iter()
        .map(|instance| (instance.representative, instance.orbit))
        .collect();
    assert_eq!(
        listed,
        [
            (Some(bindings[0].clone()), keys(&["a"])),
            (Some(bindings[1].clone()), keys(&["b"])),
        ]
    );
}
