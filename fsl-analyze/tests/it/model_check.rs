// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-124, FR-126, FR-127 and FR-128 over FR-124-AC-1's `Counter` subject
//! (`crate::counter`): the deadlock classifier, EN-1's first phase for a
//! reachable invariant (TP-1) and the deadlock-freedom item, the settlement
//! map, and the replay of a deadlock-freedom counterexample.
//!
//! Every expected path is computed independently of the engine, from the
//! Counter model's arithmetic or from a breadth-first enumeration of
//! integer pairs written here, and every reported post-state is checked by
//! the replay.
//!
//! Not covered: a TP-1 clause's `holds` atom is read through the test's own
//! [`crate::counter::Letters`], so FR-107's evaluation of an authored atom is
//! not exercised here; and a counterexample of those hand-built letters is
//! not replayed through an authored clause node (FR-337).

#[path = "model_check/spill_order.rs"]
mod spill_order;

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use std::collections::{BTreeMap, VecDeque};

use filament_exact::{Cancel, CancelCause, ScalarLimits};
use filament_exact::{Integer, ValueType};
use filament_semantic_value::bound::DomainKey;
use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, PopulationUniverse, TerminalClass};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_package::CheckedPackage;
use fsl_replay::{
    CallerLimits, CounterexampleKind, IncompleteCause, ModelCheckItem, ModelCheckLimit,
    ModelCheckLimits, ModelCheckOutcome, ProofCertificate, ReachedLimit, TemporalCounterexample,
    UndecidedCause, UndefinedLocus, DEFAULT_MAX_AUTOMATON_STATES,
};
use fsl_route::reductions::Reductions;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::counter::{
    document, document_with_ranged_parameter, instance, package_with_clauses,
    package_with_clauses_mode, package_with_mode, subject, universe, value, Letters, CONTRACT,
    UNLIMITED, ZERO,
};
use filament_semantic_value::checking::CheckMode;

const WHEN: &str = "terminal Done using v on M when { self.value = 3 };\n";
const ANY: &str = "terminal Halt using v on M any;\n";

/// What this file holds next to the shared world.
pub(crate) struct CheckExtra {
    body: String,
}

/// The Counter world: its package with `terminal`, the documents and the
/// initial snapshots of `starts`, each a list of `(key, value)`.
pub(crate) type World = crate::shared_world::World<CheckExtra>;

fn world(terminal: &str, starts: &[&[(&str, i64)]]) -> World {
    world_with(document(false), &format!("{CONTRACT}{terminal}"), starts)
}

/// The pure function whose divisor may be zero, which the Kernel checks
/// (FR-495-AC-3).
const DIVIDE: &str = "function q using v(x: Integer): Integer pure { 6 mod x }\n";

/// [`world`] with [`DIVIDE`], checked under `CheckMode::Kernel`.
fn kernel_world(terminal: &str, starts: &[&[(&str, i64)]]) -> World {
    let body = format!("{CONTRACT}{terminal}{DIVIDE}");
    world_in_mode(document(false), &body, starts, CheckMode::Kernel)
}

fn world_with(document: Vec<u8>, body: &str, starts: &[&[(&str, i64)]]) -> World {
    world_in_mode(document, body, starts, CheckMode::Linked)
}

fn temporal_worker_fixture(formula: &str) -> crate::liveness_support::Fixture {
    temporal_worker_fixture_with_starts(formula, &[("a", 0), ("b", 0), ("c", 0)])
}

fn temporal_worker_fixture_with_starts(
    formula: &str,
    starts: &[(&'static str, i64)],
) -> crate::liveness_support::Fixture {
    // The expected counter path is monotone for each object. The shared
    // counter document's type-wide `modifies value` frame also permits an
    // operation on one receiver to change every other counter, so this
    // fixture scopes the write to the receiver it invokes.
    crate::liveness_support::fixture(
        crate::analyze_reach_rulings::receiver_framed_document(),
        CONTRACT,
        "",
        formula,
        starts,
    )
}

fn large_lasso_worker_fixture(formula: &str) -> crate::liveness_support::Fixture {
    let mut document: Value =
        serde_json::from_slice(&crate::analyze_reach_rulings::receiver_framed_document())
            .expect("receiver-framed counter document");
    let types = document["types"].as_array_mut().expect("model types");
    let level = types
        .iter_mut()
        .find(|model_type| model_type["identity"] == "ix://test/counter/Level")
        .expect("counter value type");
    let upper = level["constraints"]
        .as_array_mut()
        .expect("level constraints")
        .iter_mut()
        .find(|constraint| constraint["keyword"] == "max")
        .expect("upper level bound");
    upper["operands"]["value"] = json!("16");

    let counter = types
        .iter_mut()
        .find(|model_type| model_type["identity"] == "ix://test/counter/Counter")
        .expect("counter object type");
    let mut phase = counter["fields"][0].clone();
    let phase_identity = "ix://test/counter/Counter/phase";
    phase["identity"] = json!(phase_identity);
    phase["name"] = json!("phase");
    phase["origin"]["generated"]["generatorIdentity"] = json!(phase_identity);
    phase["origin"]["generated"]["inputIdentities"] = json!([phase_identity]);
    counter["fields"]
        .as_array_mut()
        .expect("counter fields")
        .push(phase);
    let inc = counter["operations"]
        .as_array_mut()
        .expect("counter operations")
        .iter_mut()
        .find(|operation| operation["name"] == "inc")
        .expect("counter increment");
    inc["frame"]["modifies_receiver"]
        .as_array_mut()
        .expect("receiver frame")
        .push(json!(phase_identity));

    let mut fixture = crate::liveness_support::fixture(
        document.to_string().into_bytes(),
        CONTRACT,
        "",
        formula,
        &[("a", 0)],
    );
    for snapshot in fixture.documents.snapshots.values_mut() {
        let mut snapshot_document: Value =
            serde_json::from_slice(snapshot).expect("counter initialization snapshot");
        for object in snapshot_document["populations"][0]["objects"]
            .as_array_mut()
            .expect("counter snapshot objects")
        {
            object["fields"]["phase"] = json!({"integer": "0"});
        }
        *snapshot = snapshot_document.to_string().into_bytes();
    }
    fixture
}

/// [`world_with`] checked under `mode`: a unit whose divisor may be zero is
/// checked by the Kernel (FR-495-AC-3).
fn world_in_mode(
    document: Vec<u8>,
    body: &str,
    starts: &[&[(&str, i64)]],
    mode: CheckMode,
) -> World {
    let package = package_with_mode(&document, body, mode);
    let mut documents = ModelDocuments::new(document);
    let initial = starts
        .iter()
        .enumerate()
        .map(|(index, objects)| documents.start(&format!("s{index}"), objects))
        .collect();
    World {
        package,
        documents,
        initial,
        extra: CheckExtra {
            body: body.to_owned(),
        },
    }
}

fn run(
    world: &World,
    keys: &[&str],
    item: ModelCheckItem<'_>,
    max_depth: Option<usize>,
    limits: ModelCheckLimits,
    meter: ScalarLimits,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    run_in(world, &world.package, keys, item, max_depth, limits, meter)
}

/// [`run`] over `package`, the world's package with a clause declared.
fn run_in(
    world: &World,
    package: &CheckedPackage,
    keys: &[&str],
    item: ModelCheckItem<'_>,
    max_depth: Option<usize>,
    limits: ModelCheckLimits,
    meter: ScalarLimits,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    run_in_with_workers(
        world,
        package,
        keys,
        item,
        WorkerConfig {
            max_depth,
            limits,
            meter,
            workers: 1,
            reductions: Reductions::default(),
        },
    )
}

struct WorkerConfig {
    max_depth: Option<usize>,
    limits: ModelCheckLimits,
    meter: ScalarLimits,
    workers: usize,
    reductions: Reductions,
}

fn run_in_with_workers(
    world: &World,
    package: &CheckedPackage,
    keys: &[&str],
    item: ModelCheckItem<'_>,
    config: WorkerConfig,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    let WorkerConfig {
        max_depth,
        limits,
        meter,
        workers,
        reductions,
    } = config;
    check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers,
            temporal_clock_selections: &[],
            subject: subject(
                package,
                &world.documents,
                world.initial.clone(),
                keys,
                meter,
            ),
            item,
            max_depth,
            limits,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions,
        },
        &Cancel::new(),
    )
}

fn run_with_workers(
    world: &World,
    keys: &[&str],
    item: ModelCheckItem<'_>,
    max_depth: Option<usize>,
    limits: ModelCheckLimits,
    meter: ScalarLimits,
    workers: usize,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    run_with_workers_and_reductions(
        world,
        keys,
        item,
        WorkerConfig {
            max_depth,
            limits,
            meter,
            workers,
            reductions: Reductions::default(),
        },
    )
}

fn run_with_workers_and_reductions(
    world: &World,
    keys: &[&str],
    item: ModelCheckItem<'_>,
    config: WorkerConfig,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    run_in_with_workers(world, &world.package, keys, item, config)
}

fn run_temporal_fixture_with_workers(
    fixture: &crate::liveness_support::Fixture,
    atom: fn(i64) -> Option<bool>,
    limits: ModelCheckLimits,
    workers: usize,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    let letters = fixture.letters(atom);
    check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers,
            temporal_clock_selections: &fixture.temporal_clock_selections,
            subject: subject(
                &fixture.package,
                &fixture.documents,
                fixture.initial.clone(),
                &fixture.keys,
                UNLIMITED,
            ),
            item: ModelCheckItem::Clause {
                clause: &fixture.clauses[0],
                letters: &letters,
            },
            max_depth: None,
            limits,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Reductions::default(),
        },
        &Cancel::new(),
    )
}

fn deadlock(world: &World) -> ModelCheckOutcome {
    run(
        world,
        &["c"],
        ModelCheckItem::DeadlockFreedom,
        None,
        ModelCheckLimits::default(),
        UNLIMITED,
    )
    .expect("the subject is checked")
}

fn certificate_bytes(outcome: &ModelCheckOutcome) -> Vec<u8> {
    let ModelCheckOutcome::Holds { certificate, .. } = outcome else {
        panic!("expected a holding certificate, got {outcome:?}");
    };
    match certificate {
        ProofCertificate::Closure(certificate) => {
            serde_json::to_vec(certificate).expect("the closure certificate serializes")
        }
        ProofCertificate::Component(certificate) => certificate
            .canonical_bytes()
            .expect("the component certificate serializes"),
    }
}

/// FR-126's ordered worker merge over a Counter subject with at least 50
/// reachable product states: lasso paths, certificates and the state limit
/// agree across every requested worker count.
#[trace("TC-1417", "FR-126-AC-20")]
#[test]
fn workers_preserve_counter_lassos_certificates_and_state_limit() {
    // The phase field gives this single-receiver lasso a large reachable
    // product while preserving its exact value path and terminal entry.
    let violated_fixture = large_lasso_worker_fixture("always eventually holds(c.value = 0)");
    let mut violation = None;
    for workers in [1, 2, 4, 64] {
        let outcome = run_temporal_fixture_with_workers(
            &violated_fixture,
            |value| Some(value == 0),
            ModelCheckLimits::default(),
            workers,
        )
        .expect("the worker request is admitted");
        let counterexample = violated(&outcome).clone();
        let values = violated_fixture.values(&counterexample, "a");
        assert_eq!(values, [0, 1, 2, 3], "workers={workers}");
        assert_eq!(
            counterexample
                .lasso
                .as_ref()
                .map(|lasso| lasso.terminal_stutter),
            Some(true)
        );
        let entry = counterexample
            .lasso
            .as_ref()
            .expect("the lasso is recorded")
            .entry;
        assert_eq!(entry, 3, "workers={workers}");
        let stats = outcome.stats();
        if let Some((expected, expected_stats)) = &violation {
            assert_eq!(&counterexample, expected, "workers={workers}");
            assert_eq!(stats, *expected_stats, "workers={workers}");
        } else {
            assert!(stats.product_states >= 50);
            violation = Some((counterexample, stats));
        }
    }

    let held_fixture = temporal_worker_fixture("always holds(c.value <= 3)");
    let mut certificate = None;
    let mut held_stats = None;
    for workers in [1, 2, 4, 64] {
        let outcome = run_temporal_fixture_with_workers(
            &held_fixture,
            |value| Some(value <= 3),
            ModelCheckLimits::default(),
            workers,
        )
        .expect("the worker request is admitted");
        let bytes = certificate_bytes(&outcome);
        let stats = outcome.stats();
        if let Some(expected) = &certificate {
            assert_eq!(&bytes, expected, "workers={workers}");
            assert_eq!(stats, held_stats.expect("the first run recorded its stats"));
        } else {
            assert!(stats.product_states >= 50);
            certificate = Some(bytes);
            held_stats = Some(stats);
        }
    }

    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 5;
    let mut stopped = None;
    for workers in [1, 2, 4, 64] {
        let outcome = run_temporal_fixture_with_workers(
            &held_fixture,
            |value| Some(value <= 3),
            limits,
            workers,
        )
        .expect("the bounded worker request is admitted");
        let ModelCheckOutcome::Stopped {
            cause,
            limit,
            stats,
        } = outcome
        else {
            panic!("expected the five-state stop, got {outcome:?}");
        };
        assert!(matches!(cause, IncompleteCause::ResourceExhausted));
        assert_eq!(
            limit,
            Some(ReachedLimit {
                limit: ModelCheckLimit::MaxStates,
                value: 5,
            })
        );
        if let Some((expected_stats, expected_cause, expected_limit)) = &stopped {
            assert_eq!(&stats, expected_stats, "workers={workers}");
            assert!(
                matches!(
                    (&cause, expected_cause),
                    (
                        IncompleteCause::ResourceExhausted,
                        IncompleteCause::ResourceExhausted
                    )
                ),
                "workers={workers}"
            );
            assert_eq!(&limit, expected_limit, "workers={workers}");
        } else {
            stopped = Some((stats, cause, limit));
        }
    }
}

/// The capped per-pass product caches preserve a Counter lasso across worker
/// batching, including overlapping prefetch windows.
#[trace("TC-1417", "FR-126-AC-20")]
#[test]
fn parallel_counter_lasso_matches_serial_with_bounded_caches() {
    let fixture = temporal_worker_fixture("always eventually holds(c.value = 0)");
    let serial = run_temporal_fixture_with_workers(
        &fixture,
        |value| Some(value == 0),
        ModelCheckLimits::default(),
        1,
    )
    .expect("the serial request is admitted");
    let parallel = run_temporal_fixture_with_workers(
        &fixture,
        |value| Some(value == 0),
        ModelCheckLimits::default(),
        4,
    )
    .expect("the parallel request is admitted");

    let serial_counterexample = violated(&serial);
    let parallel_counterexample = violated(&parallel);
    assert_eq!(serial_counterexample, parallel_counterexample);
    assert!(serial.stats().product_states >= 50);
    assert_eq!(serial.stats(), parallel.stats());
}

/// FR-126-AC-20: the model safety and reduced expansion paths return the same
/// records as the worker count changes.
#[trace("TC-1417", "FR-126-AC-20")]
#[test]
fn model_safety_worker_modes_preserve_results() {
    let world = self::world(WHEN, &[&[("a", 0), ("b", 0), ("c", 0)]]);
    let mut expected = None;
    for workers in [1, 2, 4, 64] {
        let outcome = run_with_workers(
            &world,
            &["a", "b", "c"],
            ModelCheckItem::DeadlockFreedom,
            None,
            ModelCheckLimits::default(),
            UNLIMITED,
            workers,
        )
        .expect("the worker request is admitted");
        if let Some(expected) = &expected {
            let (
                ModelCheckOutcome::Holds {
                    certificate: actual,
                    stats: actual_stats,
                },
                ModelCheckOutcome::Holds {
                    certificate: expected,
                    stats: expected_stats,
                },
            ) = (&outcome, expected)
            else {
                panic!("every worker count settles the same Holds outcome: {outcome:?}");
            };
            assert_eq!(actual, expected, "workers={workers}");
            assert_eq!(actual_stats, expected_stats, "workers={workers}");
        } else {
            expected = Some(outcome);
        }
    }

    let reduced_world = self::world(WHEN, &[&[("a", 0), ("b", 0), ("c", 0)]]);
    let reductions = Reductions {
        partial_order: true,
        ..Reductions::default()
    };
    let mut expected_reduced = None;
    for workers in [1, 2, 4, 64] {
        let outcome = run_with_workers_and_reductions(
            &reduced_world,
            &["a", "b", "c"],
            ModelCheckItem::DeadlockFreedom,
            WorkerConfig {
                max_depth: None,
                limits: ModelCheckLimits::default(),
                meter: UNLIMITED,
                workers,
                reductions: reductions.clone(),
            },
        )
        .expect("the reduced worker request is admitted");
        if let Some(expected) = &expected_reduced {
            let (
                ModelCheckOutcome::HoldsReduced {
                    reductions: actual,
                    stats: actual_stats,
                },
                ModelCheckOutcome::HoldsReduced {
                    reductions: expected,
                    stats: expected_stats,
                },
            ) = (&outcome, expected)
            else {
                panic!("every POR worker count settles the same HoldsReduced outcome: {outcome:?}");
            };
            assert_eq!(actual, expected, "POR workers={workers}");
            assert_eq!(actual_stats, expected_stats, "POR workers={workers}");
        } else {
            expected_reduced = Some(outcome);
        }
    }
}

/// FR-126-AC-20 refuses `workers = 0` before admitting an empty subject.
#[trace("TC-1417", "FR-126-AC-20")]
#[test]
fn zero_workers_are_refused_before_empty_subject_admission() {
    let no_initial = self::world(ANY, &[]);
    let refusal = run_with_workers(
        &no_initial,
        &["c"],
        ModelCheckItem::DeadlockFreedom,
        None,
        ModelCheckLimits::default(),
        UNLIMITED,
        0,
    )
    .expect_err("zero workers are refused before the empty subject is checked");
    assert!(matches!(refusal, ModelCheckRefusal::Workers));
    assert_eq!(
        refusal.to_string(),
        "invalid_runtime_input/invalid-value: model-check workers must be nonzero"
    );
}

fn system<'w>(world: &'w World, keys: &[&str]) -> ModelSystem<'w> {
    ModelSystem::new(
        subject(
            &world.package,
            &world.documents,
            world.initial.clone(),
            keys,
            UNLIMITED,
        )
        .simulation,
    )
    .expect("the subject admits")
}

/// The value of `object` at each position of `counterexample`, read by
/// re-executing its steps: each step's post-state is the successor of its
/// transition identity whose state key it records.
fn positions(
    world: &World,
    keys: &[&str],
    counterexample: &TemporalCounterexample,
) -> Vec<ModelSimState> {
    let system = system(world, keys);
    let mut current = system
        .try_initial()
        .expect("the fixture native initial domain constructs")[counterexample.initial_state]
        .clone();
    let mut states = vec![current.clone()];
    for step in &counterexample.prefix {
        let expansion = system.successors(&current).expect("the state expands");
        current = expansion
            .successors
            .into_iter()
            .find(|(transition, state)| {
                *transition == step.transition
                    && system
                        .state_key(
                            state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .expect("encodes")
                        .0
                        .as_slice()
                        == step.post_state.as_bytes()
            })
            .map(|(_, state)| state)
            .expect("the recorded step is a successor");
        states.push(current.clone());
    }
    states
}

fn values(world: &World, counterexample: &TemporalCounterexample, object: &str) -> Vec<i64> {
    positions(world, &["c"], counterexample)
        .iter()
        .map(|state| value(state, object))
        .collect()
}

fn violated(outcome: &ModelCheckOutcome) -> &TemporalCounterexample {
    match outcome {
        ModelCheckOutcome::Violated { counterexample, .. } => counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
}

/// FR-124-AC-3: over the Counter subject, `value = 3` is the one terminal
/// state, deadlocked under `None` and intended under `When` and `Any`;
/// `value = 0` to `2` are not terminal under any declaration. The
/// classifier reads the state and its expansion alone and takes no fairness
/// set as input, so no fairness constraint of an item can change a
/// classification.
#[trace("TC-519", "FR-124-AC-3")]
#[test]
fn the_terminal_state_is_deadlocked_only_without_a_declaration_covering_it() {
    for (terminal, at_three) in [
        ("", TerminalClass::Deadlocked),
        (WHEN, TerminalClass::Intended),
        (ANY, TerminalClass::Intended),
    ] {
        let starts: Vec<Vec<(&str, i64)>> = (0..=3).map(|value| vec![("c", value)]).collect();
        let starts: Vec<&[(&str, i64)]> = starts.iter().map(Vec::as_slice).collect();
        let world = world(terminal, &starts);
        let system = system(&world, &["c"]);
        for (index, state) in system
            .try_initial()
            .expect("the fixture native initial domain constructs")
            .iter()
            .enumerate()
        {
            let expansion = system.successors(state).expect("the state expands");
            let class = system
                .terminal_class(state, !expansion.successors.is_empty())
                .expect("the state classifies");
            let expected = if index == 3 {
                at_three.clone()
            } else {
                TerminalClass::NotTerminal
            };
            assert_eq!(class, expected, "{terminal:?} at value {index}");
        }
    }
}

#[trace("TC-519", "FR-124-AC-5", "FR-124-AC-8")]
#[test]
fn terminal_when_self_ranges_over_every_object_and_is_vacuous_when_empty() {
    for (objects, expected) in [
        (vec![("c1", 3), ("c2", 3)], TerminalClass::Intended),
        (vec![("c1", 3), ("c2", 2)], TerminalClass::Deadlocked),
        (vec![], TerminalClass::Intended),
    ] {
        let world = world(WHEN, &[&objects]);
        let keys: Vec<_> = objects.iter().map(|(key, _)| *key).collect();
        let system = system(&world, &keys);
        assert_eq!(
            system
                .terminal_class(
                    &system
                        .try_initial()
                        .expect("the fixture native initial domain constructs")[0],
                    false
                )
                .expect("classifies"),
            expected
        );
    }
}

#[trace("TC-519", "FR-124-AC-8", "TC-1076", "FR-391-AC-9")]
#[test]
fn terminal_when_population_predicates_are_read_once_even_without_objects() {
    for domain in ["M::counters", "allInstances<M::Counter>(M::counters)"] {
        for (quantifier, empty) in [
            ("exists", TerminalClass::Deadlocked),
            ("forall", TerminalClass::Intended),
        ] {
            let terminal = format!("terminal Done using v on M when {{ {quantifier}(c in {domain} : c.value = 3) }};\n");
            for (objects, expected) in [
                (vec![("a", 3), ("b", 3)], TerminalClass::Intended),
                (vec![("a", 2), ("b", 1)], TerminalClass::Deadlocked),
                (vec![], empty),
            ] {
                let world = world(&terminal, &[&objects]);
                let keys: Vec<_> = objects.iter().map(|(key, _)| *key).collect();
                let system = system(&world, &keys);
                assert_eq!(
                    system
                        .terminal_class(
                            &system
                                .try_initial()
                                .expect("the fixture native initial domain constructs")[0],
                            false
                        )
                        .expect("classifies"),
                    expected,
                    "{terminal} {objects:?}"
                );
            }
        }
    }
}

#[trace("TC-519", "FR-124-AC-6")]
#[test]
fn terminal_when_quantifies_two_populations_at_the_reachable_terminal_state() {
    use serde_json::json;
    let mut model: serde_json::Value = serde_json::from_slice(&document(false)).expect("JSON");
    let mut gate = model["types"][1].clone();
    gate["identity"] = json!("ix://test/counter/Gate");
    gate["displayName"] = gate["identity"].clone();
    let mut open = gate["fields"][0].clone();
    open["identity"] = json!("ix://test/counter/Gate/open");
    open["name"] = json!("open");
    open["typeRef"] = json!("ix://filament/native/Boolean");
    gate["fields"] = json!([open]);
    let mut release = gate["operations"][0].clone();
    release["identity"] = json!("ix://test/counter/Gate/release");
    release["name"] = json!("release");
    release["frame"]["modifies"] = json!(["ix://test/counter/Gate/open"]);
    gate["operations"] = json!([release]);
    model["types"].as_array_mut().expect("types").push(gate);
    let mut gates = model["populations"][0].clone();
    gates["identity"] = json!("ix://test/counter/gates");
    gates["displayName"] = gates["identity"].clone();
    gates["members"] = json!(["ix://test/counter/Gate"]);
    model["populations"]
        .as_array_mut()
        .expect("populations")
        .push(gates);
    let model = serde_json::to_vec(&model).expect("JSON");
    let body = format!("{CONTRACT}\npre Closed using v on M::Gate::release {{ not self.open }}\npost Released using v on M::Gate::release {{ self.open }}\nterminal Done using v on M when {{ forall(c in M::counters : c.value = 3) and forall(g in M::gates : g.open) }};\n");
    let (package, _) = package_with_clauses(&model, &body, &[]);
    let mut documents = ModelDocuments::new(model);
    let start = documents.start("start", &[("c1", 0)]);
    let bytes = documents.snapshots.get_mut(&start).expect("snapshot");
    let mut snapshot: serde_json::Value = serde_json::from_slice(bytes).expect("JSON");
    snapshot["populations"].as_array_mut().expect("populations").push(json!({
        "population": "ix://test/counter/gates", "complete": true,
        "objects": [{"key": "g1", "type": "ix://test/counter/Gate", "fields": {"open": {"boolean": false}}}]
    }));
    *bytes = serde_json::to_vec(&snapshot).expect("JSON");
    let mut request = subject(&package, &documents, vec![start], &["c1"], UNLIMITED).simulation;
    request.universes.push(PopulationUniverse {
        population: crate::counter::key("gates"),
        keys: vec!["g1".to_owned()],
    });
    let system = ModelSystem::new(request).expect("two-population subject");
    let mut queue: VecDeque<_> = system
        .try_initial()
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .collect();
    let mut seen = std::collections::BTreeSet::new();
    let mut terminals = 0;
    while let Some(state) = queue.pop_front() {
        if !seen.insert(
            system
                .state_key(
                    &state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .expect("key")
                .0,
        ) {
            continue;
        }
        let expansion = system.successors(&state).expect("expands");
        if expansion.successors.is_empty() {
            terminals += 1;
            assert_eq!(value(&state, "c1"), 3);
            assert!(matches!(
                state.state().populations[&crate::counter::key("gates")]["g1"].fields
                    [&crate::counter::key("Gate/open")],
                filament_exact::Value::Boolean(true)
            ));
            assert_eq!(
                system.terminal_class(&state, false).expect("classifies"),
                TerminalClass::Intended
            );
        }
        queue.extend(expansion.successors.into_iter().map(|(_, state)| state));
    }
    assert_eq!(terminals, 1);
    assert_eq!(seen.len(), 8);
}

#[trace("TC-519", "FR-124-AC-10")]
#[test]
fn terminal_when_false_outweighs_undefined_regardless_of_object_order() {
    let mut document: serde_json::Value = serde_json::from_slice(&document(false)).expect("JSON");
    document["types"][1]["operations"] = serde_json::json!([]);
    let document = serde_json::to_vec(&document).expect("JSON");
    let terminal = "terminal Done using v on M when { q(2 - self.value) = 1 or self.value = 3 };\nfunction q using v(x: Integer): Integer pure { 3 mod x }\n";
    for (first, second, expected) in [(2, 1, 0), (1, 2, 0), (2, 3, 1), (0, 3, 2)] {
        let world = world_in_mode(
            document.clone(),
            terminal,
            &[&[("c1", first), ("c2", second)]],
            CheckMode::Kernel,
        );
        let system = system(&world, &["c1", "c2"]);
        let class = system
            .terminal_class(
                &system
                    .try_initial()
                    .expect("the fixture native initial domain constructs")[0],
                false,
            )
            .expect("classifies");
        match expected {
            0 => assert_eq!(class, TerminalClass::Deadlocked),
            1 => {
                assert!(
                    matches!(class, TerminalClass::Undefined { .. }),
                    "{class:?}"
                );
                let outcome = run(
                    &world,
                    &["c1", "c2"],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    ModelCheckLimits::default(),
                    UNLIMITED,
                )
                .expect("checked");
                let counterexample = violated(&outcome);
                let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind
                else {
                    panic!("undefined terminal: {counterexample:?}")
                };
                assert!(matches!(evaluation.site.locus, UndefinedLocus::Terminal(_)));
                assert_eq!(
                    evaluation.cause,
                    UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
                );
            }
            _ => assert_eq!(class, TerminalClass::Intended),
        }
    }
}

/// Verifies the deadlock half of FR-126-AC-3 (its terminal-stutter lasso is
/// `liveness::a_behaviour_that_ends_is_the_lasso_whose_loop_is_the_terminal_stutter_step`):
/// with no `terminal` declaration the
/// deadlock-freedom item is violated with `kind: Deadlock` and the prefix
/// `0 -inc-> 1 -inc-> 2 -inc-> 3`; with a `When` declaration covering 3, or
/// `Any`, it holds after exploring the four states.
#[trace("TC-521", "FR-126-AC-3")]
#[test]
fn deadlock_freedom_is_violated_at_the_unintended_terminal_state() {
    let world = self::world("", &[&[("c", 0)]]);
    let outcome = deadlock(&world);
    let counterexample = violated(&outcome);
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    assert_eq!(values(&world, counterexample, "c"), [0, 1, 2, 3]);
    assert_eq!(counterexample.initial_state, 0);
    assert_eq!(counterexample.over_binding, None);
    assert!(counterexample.fairness.is_empty());
    assert_eq!(counterexample.len(), 3);
    for step in &counterexample.prefix {
        assert!(
            format!("{:?}", step.transition).contains("Counter/inc"),
            "every step is inc: {:?}",
            step.transition
        );
    }
    assert_eq!(counterexample.trace_position(), None);

    for terminal in [WHEN, ANY] {
        let world = self::world(terminal, &[&[("c", 0)]]);
        match deadlock(&world) {
            ModelCheckOutcome::Holds { stats, .. } => {
                assert_eq!(stats.product_states, 4, "{terminal}");
                assert_eq!(stats.product_edges, 3, "{terminal}");
                assert_eq!(stats.depth, 3, "{terminal}");
            }
            other => panic!("{terminal}: expected Holds, got {other:?}"),
        }
    }
}

/// A two-counter state: `(a, b)`.
type Pair = (i64, i64);

/// A breadth-first enumeration of the two-counter subject, written from
/// FR-120's semantics of the fixture: `inc` with receiver `x` needs `x < 3`
/// and sets `x` to `x + 1`, and since its frame grants the `value` field of
/// every counter while its postcondition constrains the receiver alone, the
/// other counter takes each value in `0..=3`. Successors are in canonical
/// order: `inc(a)` before `inc(b)` (receiver key `a` before `b`), then by
/// post-state, `(a, b)` ascending. Returns the reachable states in
/// discovery order, the number of edges, and each state's first-found
/// predecessor.
fn pairs() -> (Vec<Pair>, usize, BTreeMap<Pair, Pair>) {
    let mut order = vec![(0, 0)];
    let mut parent = BTreeMap::new();
    let mut queue = VecDeque::from([(0, 0)]);
    let mut edges = 0;
    while let Some((a, b)) = queue.pop_front() {
        let mut successors = Vec::new();
        if a < 3 {
            successors.extend((0..=3).map(|other| (a + 1, other)));
        }
        if b < 3 {
            successors.extend((0..=3).map(|other| (other, b + 1)));
        }
        for next in successors {
            edges += 1;
            if !order.contains(&next) {
                order.push(next);
                parent.insert(next, (a, b));
                queue.push_back(next);
            }
        }
    }
    (order, edges, parent)
}

/// FR-126 "First phase" against an explicit enumeration: over two counters,
/// the deadlock-freedom item is violated at `(3, 3)`, the only terminal
/// state, by the breadth-first tree path the enumeration finds, and with
/// `terminal any` it holds after exploring every one of the 16 states and
/// 96 edges.
#[trace("TC-521")]
#[test]
fn the_deadlock_path_and_counts_match_an_explicit_enumeration() {
    let (order, edges, parent) = pairs();
    assert_eq!((order.len(), edges), (16, 96));
    let mut expected = vec![(3, 3)];
    while let Some(previous) = parent.get(expected.last().expect("a state")) {
        expected.push(*previous);
    }
    expected.reverse();

    let world = self::world("", &[&[("a", 0), ("b", 0)]]);
    let outcome = run(
        &world,
        &["a", "b"],
        ModelCheckItem::DeadlockFreedom,
        None,
        ModelCheckLimits::default(),
        UNLIMITED,
    )
    .expect("checked");
    let counterexample = violated(&outcome);
    let reached: Vec<(i64, i64)> = positions(&world, &["a", "b"], counterexample)
        .iter()
        .map(|state| (value(state, "a"), value(state, "b")))
        .collect();
    assert_eq!(reached, expected);
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    let discovered = order
        .iter()
        .position(|state| *state == (3, 3))
        .expect("reachable");
    assert_eq!(
        outcome.stats().product_states,
        u64::try_from(order.len()).expect("small"),
        "every state is discovered before (3, 3), number {discovered}, is expanded"
    );

    let world = self::world(ANY, &[&[("a", 0), ("b", 0)]]);
    let outcome = run(
        &world,
        &["a", "b"],
        ModelCheckItem::DeadlockFreedom,
        None,
        ModelCheckLimits::default(),
        UNLIMITED,
    )
    .expect("checked");
    let ModelCheckOutcome::Holds { stats, .. } = outcome else {
        panic!("expected Holds, got {outcome:?}");
    };
    assert_eq!((stats.product_states, stats.product_edges), (16, 96));
}

fn invariant(
    world: &World,
    keys: &[&str],
    formula: &str,
    atom: fn(i64) -> Option<bool>,
) -> ModelCheckOutcome {
    invariant_in_mode(world, keys, formula, atom, CheckMode::Linked)
}

/// [`invariant`] with the clause checked under `mode`.
fn invariant_in_mode(
    world: &World,
    keys: &[&str],
    formula: &str,
    atom: fn(i64) -> Option<bool>,
    mode: CheckMode,
) -> ModelCheckOutcome {
    let (package, clauses) = package_with_clauses_mode(
        &world.documents.document,
        &world.extra.body,
        &[("C", "", formula)],
        mode,
    );
    let [clause] = clauses.as_slice() else {
        panic!("one declared clause");
    };
    let letters = Letters { atom };
    run_in(
        world,
        &package,
        keys,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
        None,
        ModelCheckLimits::default(),
        UNLIMITED,
    )
    .expect("checked")
}

/// Verifies the TP-1 half of FR-126-AC-2, over the Counter subject rather
/// than ADR-018 §6's; its TP-2 `on each` rows are not verified, since this
/// phase decides TP-1 alone. Over Counter: `always holds(c.value
/// <= 3)` holds after every reachable state is examined; `always
/// holds(c.value != 2)` is violated with `kind: Formula`, the prefix `0
/// -inc-> 1 -inc-> 2` and `over_binding` `c`, its trace position 2.
#[trace("TC-521")]
#[test]
fn a_reachable_invariant_holds_or_is_violated_at_its_first_bad_state() {
    let world = self::world("", &[&[("c", 0)]]);
    match invariant(&world, &["c"], "always holds(c.value <= 3)", |v| {
        Some(v <= 3)
    }) {
        ModelCheckOutcome::Holds { stats, .. } => assert_eq!(stats.product_states, 4),
        other => panic!("expected Holds, got {other:?}"),
    }
    let outcome = invariant(&world, &["c"], "always holds(c.value != 2)", |v| {
        Some(v != 2)
    });
    let counterexample = violated(&outcome);
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    assert_eq!(values(&world, counterexample, "c"), [0, 1, 2]);
    assert_eq!(counterexample.over_binding, Some(instance("c")));
    assert_eq!(counterexample.trace_position(), Some(2));
}

/// A horizon that ends at a terminal state leaves nothing unexplored when
/// the terminal stutter coalesces with that state: over the Counter subject,
/// whose chain ends at value 3 at depth 3, `always holds(c.value <= 3)` with
/// horizon 3 holds, while horizon 2 stops at `BoundReached{2}`.
#[test]
fn a_horizon_at_a_terminal_state_whose_stutter_coalesces_still_holds() {
    let world = self::world("", &[&[("c", 0)]]);
    let (package, clauses) = package_with_clauses(
        &world.documents.document,
        &world.extra.body,
        &[("C", "", "always holds(c.value <= 3)")],
    );
    let [clause] = clauses.as_slice() else {
        panic!("one declared clause");
    };
    let letters = Letters {
        atom: |v| Some(v <= 3),
    };
    let with = |max_depth| {
        run_in(
            &world,
            &package,
            &["c"],
            ModelCheckItem::Clause {
                clause,
                letters: &letters,
            },
            max_depth,
            ModelCheckLimits::default(),
            UNLIMITED,
        )
        .expect("checked")
    };
    assert!(matches!(
        with(Some(2)),
        ModelCheckOutcome::BoundReached { depth: 2, .. }
    ));
    let outcome = with(Some(3));
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
}

/// The bound instance a formula violation names is the first instance, in
/// binding order, whose atom is false at the violating state: over two
/// counters `a` (initial 2) and `b` (initial 0), `always holds(c.value !=
/// 3)` is first false for `a`, at `(3, 0)`.
#[trace("TC-521")]
#[test]
fn a_violation_names_the_first_bound_instance_that_is_false() {
    let world = self::world("", &[&[("a", 2), ("b", 0)]]);
    let outcome = invariant(&world, &["a", "b"], "always holds(c.value != 3)", |v| {
        Some(v != 3)
    });
    let counterexample = violated(&outcome);
    let last = positions(&world, &["a", "b"], counterexample)
        .last()
        .map(|state| (value(state, "a"), value(state, "b")))
        .expect("a state");
    assert_eq!(last, (3, 0));
    assert_eq!(counterexample.over_binding, Some(instance("a")));
}

/// Verifies the TP-1 half of FR-126-AC-9; its TP-4 claim, the `kind:
/// Formula` conjunction and the TP-2 `Holds` are not verified. Over the
/// Counter subject: `always holds(q(2 -
/// c.value) >= 0)` (the spec writes the division `/`; S3 types `mod`, not
/// `/`, over integers, so the test uses `mod` inside the Kernel-checked
/// function `q`, FR-495-AC-3) is violated with the prefix `0 -inc-> 1 -inc-> 2` and
/// `kind: UndefinedEvaluation{where: position 2, cause: division-by-zero}`,
/// at the clause's atom.
#[trace("TC-537", "FR-126-AC-9")]
#[test]
fn an_undefined_atom_refutes_at_the_first_position_it_is_undefined() {
    let world = kernel_world("", &[&[("c", 0)]]);
    let formula = "always holds(q(2 - c.value) >= 0)";
    let outcome = invariant_in_mode(
        &world,
        &["c"],
        formula,
        |v| (v != 2).then(|| 6 % (2 - v) >= 0),
        CheckMode::Kernel,
    );
    let counterexample = violated(&outcome);
    assert_eq!(values(&world, counterexample, "c"), [0, 1, 2]);
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("expected an undefined evaluation: {counterexample:?}");
    };
    assert_eq!(evaluation.site.position, 2);
    assert!(matches!(evaluation.site.locus, UndefinedLocus::Atom(_)));
    assert_eq!(
        evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    let last = positions(&world, &["c"], counterexample);
    let state_key = system(&world, &["c"])
        .state_key(
            last.last().expect("a state"),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("encodes")
        .1;
    assert_eq!(evaluation.site.state_key, state_key);
    assert_eq!(counterexample.trace_position(), Some(2));
}

/// Verifies the deadlock half of FR-126-AC-9 (its other halves are listed
/// above), its division written `mod` inside a Kernel-checked function
/// (FR-495-AC-3): with `terminal when q(3 - self.value) = 0`, `q(x) = 6 mod x`, the deadlock-freedom item is violated with the prefix to value 3 and
/// `kind: UndefinedEvaluation{where: position 3, cause: division-by-zero}`
/// at the declaration of `M`. ADR-018 UE-6: an undefined precondition
/// guard refutes the item at the expanded state, naming the guarded
/// transition, never reading the step as disabled.
#[trace("TC-537", "FR-126-AC-9")]
#[test]
fn an_undefined_model_side_expression_refutes_the_deadlock_item() {
    let world = kernel_world(
        "terminal Done using v on M when { q(3 - self.value) = 0 };\n",
        &[&[("c", 0)]],
    );
    let outcome = deadlock(&world);
    let counterexample = violated(&outcome);
    assert_eq!(values(&world, counterexample, "c"), [0, 1, 2, 3]);
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("expected an undefined evaluation: {counterexample:?}");
    };
    assert_eq!(evaluation.site.position, 3);
    assert_eq!(
        evaluation.site.locus,
        UndefinedLocus::Terminal(fsl_eval::simulation::model::TerminalModel::new(
            "test/counter",
            "M"
        ))
    );
    assert_eq!(
        evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );

    let guarded = "pre CanInc using v on M::Counter::inc { q(2 - self.value) >= 0 }\n\
                   post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n";
    let world = world_in_mode(
        document(false),
        &format!("{guarded}{DIVIDE}"),
        &[&[("c", 0)]],
        CheckMode::Kernel,
    );
    let outcome = deadlock(&world);
    let counterexample = violated(&outcome);
    assert_eq!(values(&world, counterexample, "c"), [0, 1, 2]);
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("expected an undefined evaluation: {counterexample:?}");
    };
    assert_eq!(evaluation.site.position, 2);
    assert_eq!(
        evaluation.site.locus,
        UndefinedLocus::Contract("CanInc".to_owned())
    );
    assert!(
        format!("{:?}", evaluation.site.transition).contains("Counter/inc"),
        "the guard names inc: {:?}",
        evaluation.site.transition
    );
}

/// FR-126 limits over the Counter subject's deadlock-freedom item: a
/// horizon of 2 completes without the depth-3 deadlock and settles
/// `BoundReached{2}`, a horizon of 3 finds it; `max_states` 2 and
/// `max_transitions` 1 stop the run naming the limit and its value; an
/// already-cancelled handle stops it with no limit; a zero evaluation meter
/// stops it at `inc`'s precondition naming the meter, 0.
#[trace("TC-521", "FR-126-AC-8", "FR-126-AC-19", "FR-255-AC-13")]
#[test]
fn limits_and_cancellation_stop_the_run_naming_what_stopped_it() {
    let world = self::world("", &[&[("c", 0)]]);
    let with = |max_depth, limits, meter| {
        run(
            &world,
            &["c"],
            ModelCheckItem::DeadlockFreedom,
            max_depth,
            limits,
            meter,
        )
        .expect("checked")
    };
    let defaults = ModelCheckLimits::default();
    assert!(matches!(
        with(Some(2), defaults, UNLIMITED),
        ModelCheckOutcome::BoundReached { depth: 2, .. }
    ));
    assert_eq!(
        violated(&with(Some(3), defaults, UNLIMITED)).kind,
        CounterexampleKind::Deadlock
    );
    let stopped = |outcome: ModelCheckOutcome| match outcome {
        ModelCheckOutcome::Stopped { cause, limit, .. } => (cause, limit),
        other => panic!("expected a stopped run, got {other:?}"),
    };
    let mut states = defaults;
    states.limits.max_states = 2;
    let (cause, limit) = stopped(with(None, states, UNLIMITED));
    assert!(matches!(cause, IncompleteCause::ResourceExhausted));
    assert_eq!(
        limit,
        Some(ReachedLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 2
        })
    );
    let raised_states = CallerLimits::from_operands(["model_check.max_states=3"])
        .expect("the settings operation accepts the model-check limit")
        .engines
        .model_check;
    assert_eq!(raised_states.limits.max_states, 3);
    let (cause, limit) = stopped(with(None, raised_states, UNLIMITED));
    assert!(matches!(cause, IncompleteCause::ResourceExhausted));
    assert_eq!(
        limit,
        Some(ReachedLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 3
        })
    );
    let mut transitions = defaults;
    transitions.limits.max_transitions = 1;
    let (cause, limit) = stopped(with(None, transitions, UNLIMITED));
    assert!(matches!(cause, IncompleteCause::ResourceExhausted));
    assert_eq!(
        limit,
        Some(ReachedLimit {
            limit: ModelCheckLimit::MaxTransitions,
            value: 1
        })
    );
    let (cause, limit) = stopped(with(None, defaults, ZERO));
    assert!(matches!(cause, IncompleteCause::ResourceExhausted));
    assert_eq!(
        limit,
        Some(ReachedLimit {
            limit: ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::ValueOccurrences
            },
            value: 0,
        })
    );
    let mut candidate_subject = subject(
        &world.package,
        &world.documents,
        world.initial.clone(),
        &["c"],
        UNLIMITED,
    );
    candidate_subject.simulation.limits.expansion.max_candidates = 1;
    let candidate_stop = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: candidate_subject,
            item: ModelCheckItem::DeadlockFreedom,
            max_depth: None,
            limits: defaults,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &Cancel::new(),
    )
    .expect("checked");
    let (cause, limit) = stopped(candidate_stop);
    assert!(matches!(cause, IncompleteCause::ResourceExhausted));
    let reached = limit.expect("candidate bound stopped expansion");
    assert_eq!(reached.limit, ModelCheckLimit::MaxCandidates);
    assert_eq!(reached.value, 1);
    assert_eq!(reached.limit.setting(), "expansion.max_candidates");
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let cancelled = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject(
                &world.package,
                &world.documents,
                world.initial.clone(),
                &["c"],
                UNLIMITED,
            ),
            item: ModelCheckItem::DeadlockFreedom,
            max_depth: None,
            limits: defaults,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &cancel,
    )
    .expect("checked");
    let (cause, limit) = stopped(cancelled);
    assert!(matches!(
        cause,
        IncompleteCause::Cancelled {
            source: CancelCause::Requested
        }
    ));
    assert_eq!(limit, None);
}

/// FR-126-AC-19: the settings operation given `accounting.work_units=1000000`
/// raises the bound that stopped the run, so the same check that stopped at
/// `work_units` 0 no longer stops there. The meter is the operation's
/// accounting limits, raised to every counter's `UNLIMITED` bound except the
/// one the operand names. The candidate bound is raised by its own
/// `max_candidates` limit (1000000), the bound `expansion.max_candidates`
/// names.
#[trace("TC-521", "FR-126-AC-19")]
#[test]
fn raising_the_reached_bound_lets_the_run_continue() {
    let world = self::world("", &[&[("c", 0)]]);
    let defaults = ModelCheckLimits::default();
    let stopped_at = |meter| match run(
        &world,
        &["c"],
        ModelCheckItem::DeadlockFreedom,
        None,
        defaults,
        meter,
    )
    .expect("checked")
    {
        ModelCheckOutcome::Stopped { limit, .. } => limit,
        other => {
            assert_eq!(
                violated(&other).kind,
                CounterexampleKind::Deadlock,
                "a run that is not stopped finds the depth-3 deadlock"
            );
            None
        }
    };
    let work_units = |meter: ScalarLimits| ScalarLimits {
        work_units: meter.work_units,
        ..UNLIMITED
    };
    let reached = stopped_at(work_units(ZERO)).expect("work_units 0 stops the run");
    assert_eq!(reached.limit.setting(), "accounting.work_units");
    assert_eq!(reached.value, 0);
    let operand = format!("{}=1000000", reached.limit.setting());
    let raised = CallerLimits::from_operands([operand.as_str()])
        .expect("the settings operation accepts the reached limit's setting")
        .accounting
        .0;
    assert_eq!(raised.work_units, 1_000_000);
    assert_eq!(stopped_at(work_units(raised)), None);

    let candidates = |max_candidates| {
        let mut candidate_subject = subject(
            &world.package,
            &world.documents,
            world.initial.clone(),
            &["c"],
            UNLIMITED,
        );
        candidate_subject.simulation.limits.expansion.max_candidates = max_candidates;
        check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: candidate_subject,
                item: ModelCheckItem::DeadlockFreedom,
                max_depth: None,
                limits: defaults,
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &Cancel::new(),
        )
        .expect("checked")
    };
    let ModelCheckOutcome::Stopped { limit, .. } = candidates(1) else {
        panic!("max_candidates 1 stops the run")
    };
    assert_eq!(
        limit.expect("the candidate bound").limit.setting(),
        "expansion.max_candidates"
    );
    let raised_candidates = CallerLimits::from_operands(["expansion.max_candidates=1000000"])
        .expect("the settings operation accepts the expansion limit")
        .engines
        .expansion
        .expect("the caller supplied an expansion limit")
        .max_candidates;
    assert_eq!(raised_candidates, 1_000_000);
    assert_eq!(
        violated(&candidates(raised_candidates)).kind,
        CounterexampleKind::Deadlock
    );
}

#[trace("TC-521", "FR-126-AC-5", "FR-126-AC-19", "FR-127-AC-4")]
#[test]
fn a_terminal_when_meter_denial_stops_deadlock_check() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&document(false)).expect("counter model document");
    document["types"][1]["operations"] = serde_json::json!([]);
    let document = serde_json::to_vec(&document).expect("model document");
    let world = world_with(
        document,
        "terminal Done using v on M when { self.value = 0 };\n",
        &[&[("c", 0)]],
    );
    let outcome = run(
        &world,
        &["c"],
        ModelCheckItem::DeadlockFreedom,
        None,
        ModelCheckLimits::default(),
        ZERO,
    )
    .expect("checked");
    let ModelCheckOutcome::Stopped { cause, limit, .. } = outcome else {
        panic!("terminal predicate exhaustion stops the run: {outcome:?}");
    };
    assert!(matches!(cause, IncompleteCause::ResourceExhausted));
    let reached = limit.expect("denied meter counter");
    assert_eq!(
        reached.limit,
        ModelCheckLimit::EvaluationMeter {
            counter: filament_exact::LimitKind::ValueOccurrences
        }
    );
    assert_eq!(reached.value, 0);
    assert_eq!(reached.limit.setting(), "accounting.value_occurrences");
}

/// Verifies the cancelled-handle row of FR-126-AC-5 over a TP-1 clause: the
/// clause's root is resolved from the package, and a handle cancelled before
/// the call stops that resolution, so the run returns `Stopped{Cancelled,
/// None}` rather than refusing.
#[trace("TC-521", "FR-126-AC-5")]
#[test]
fn a_cancelled_handle_stops_a_tp1_clause_run_rather_than_refusing() {
    let world = self::world("", &[&[("c", 0)]]);
    let (package, clauses) = package_with_clauses(
        &world.documents.document,
        &world.extra.body,
        &[("C", "", "always holds(c.value <= 3)")],
    );
    let [clause] = clauses.as_slice() else {
        panic!("one declared clause");
    };
    let letters = Letters {
        atom: |v| Some(v <= 3),
    };
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let outcome = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject(
                &package,
                &world.documents,
                world.initial.clone(),
                &["c"],
                UNLIMITED,
            ),
            item: ModelCheckItem::Clause {
                clause,
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &cancel,
    )
    .expect("a cancelled handle is an outcome, not a refusal");
    assert!(
        matches!(
            outcome,
            ModelCheckOutcome::Stopped {
                cause: IncompleteCause::Cancelled {
                    source: CancelCause::Requested
                },
                limit: None,
                ..
            }
        ),
        "{outcome:?}"
    );
}

/// Verifies the limits half of FR-126-AC-8, not all of it:
/// `ModelCheckLimits::default()` is FR-101's
/// `ExplorationLimits::default()` (10,000,000 states, 100,000,000 transitions) and
/// 1,048,576 automaton states; `max_automaton_states` 1 stops a run at the
/// monitor's second state, naming the limit.
#[trace("TC-536")]
#[test]
fn the_limits_publish_their_defaults() {
    let defaults = ModelCheckLimits::default();
    assert_eq!(defaults.limits.max_states, 10_000_000);
    assert_eq!(defaults.limits.max_transitions, 100_000_000);
    assert_eq!(defaults.max_automaton_states, 1_048_576);
    assert_eq!(DEFAULT_MAX_AUTOMATON_STATES, 1 << 20);

    let world = self::world("", &[&[("c", 0)]]);
    let tight = ModelCheckLimits {
        max_automaton_states: 1,
        ..defaults
    };
    let outcome = run(
        &world,
        &["c"],
        ModelCheckItem::DeadlockFreedom,
        None,
        tight,
        UNLIMITED,
    )
    .expect("checked");
    assert!(
        matches!(
            outcome,
            ModelCheckOutcome::Stopped {
                limit: Some(ReachedLimit {
                    limit: ModelCheckLimit::MaxAutomatonStates,
                    value: 1
                }),
                ..
            }
        ),
        "{outcome:?}"
    );
}

/// FR-125 and ADR-016 EX-10: a subject with no initial state is
/// `Undecided(NoInitialState)` before any state is explored; FR-126's
/// pre-check: a subject with an operation parameter no finite domain bounds
/// is refused `RequiresBound` before exploring.
#[trace("TC-521")]
#[test]
fn an_empty_or_unbounded_subject_explores_nothing() {
    let world = self::world("", &[]);
    assert!(matches!(
        deadlock(&world),
        ModelCheckOutcome::Undecided {
            cause: UndecidedCause::NoInitialState,
            stats,
        } if stats.product_states == 0
    ));

    let world = world_with(document(true), CONTRACT, &[&[("c", 0)]]);
    let refusal = run(
        &world,
        &["c"],
        ModelCheckItem::DeadlockFreedom,
        None,
        ModelCheckLimits::default(),
        UNLIMITED,
    )
    .expect_err("an unbounded parameter");
    assert!(
        matches!(&refusal, ModelCheckRefusal::RequiresBound(_)),
        "{refusal:?}"
    );
}

/// FSpec FR-361-AC-8 (FSpec TC-294): a clause with zero instances is
/// `Undecided(NoInstance)` before any state is explored; the same clause
/// over a population with no universe is refused `RequiresBound` naming that
/// population, never `NoInstance`. The zero instances come from the
/// subject's empty universe of `counters`.
#[trace("TC-520", "FSpec-FR-361-AC-8")]
#[test]
fn zero_instances_report_no_instance_after_the_requires_bound_pre_check() {
    let empty = self::world("", &[&[]]);
    let world = self::world("", &[&[("c", 0)]]);
    let (package, clauses) = package_with_clauses(
        &world.documents.document,
        &world.extra.body,
        &[("C", "", "always holds(c.value <= 3)")],
    );
    let [clause] = clauses.as_slice() else {
        panic!("one declared clause");
    };
    let letters = Letters {
        atom: |_| Some(true),
    };
    let item = || ModelCheckItem::Clause {
        clause,
        letters: &letters,
    };
    let outcome = run_in(
        &empty,
        &package,
        &[],
        item(),
        None,
        ModelCheckLimits::default(),
        UNLIMITED,
    )
    .expect("checked");
    assert!(matches!(
        outcome,
        ModelCheckOutcome::Undecided {
            cause: UndecidedCause::NoInstance,
            stats,
        } if stats.product_states == 0
    ));

    let mut no_universe = subject(
        &package,
        &world.documents,
        world.initial.clone(),
        &["c"],
        UNLIMITED,
    );
    no_universe.simulation.universes = Vec::new();
    let refusal = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: no_universe,
            item: item(),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &Cancel::new(),
    )
    .expect_err("no universe");
    let roots = unbounded_roots(&refusal);
    assert_eq!(roots.len(), 1, "{roots:?}");
    assert_eq!(roots[0].1, DomainKind::Population);
    let held: Vec<_> = system_without_universe(&world)
        .domains()
        .into_iter()
        .filter(|(_, value_type)| matches!(value_type, ValueType::Population(_)))
        .collect();
    let [(population, _)] = held.as_slice() else {
        panic!("one population root: {held:?}");
    };
    assert_eq!(
        roots[0].0,
        DomainKey::Node {
            node: population.clone(),
            path: Vec::new()
        }
    );
}

/// FR-125-AC-4, over the Counter subject: a clause `over (c: M::Counter)`,
/// checked once, has one instance per key of the subject's universe, in
/// universe order, `b` then `a` over `[b, a]` and `a` alone over `[a]`; a
/// subject whose `initial` list is empty is `NoInitialState` before any
/// state is explored, for a clause item.
#[trace("TC-520", "FR-125-AC-4")]
#[test]
fn a_clause_over_a_subject_with_no_initial_state_explores_nothing() {
    let pair = self::world("", &[&[("a", 0), ("b", 1)]]);
    let (_, clauses) = package_with_clauses(
        &pair.documents.document,
        &pair.extra.body,
        &[("C", "", "always holds(c.value <= 3)")],
    );
    let over = &clauses[0].over().1;
    assert_eq!(
        system(&pair, &["b", "a"]).instances(over),
        Ok(vec![instance("b"), instance("a")])
    );
    let one = self::world("", &[&[("a", 0)]]);
    assert_eq!(
        system(&one, &["a"]).instances(over),
        Ok(vec![instance("a")])
    );

    let world = self::world("", &[]);
    let (package, clauses) = package_with_clauses(
        &world.documents.document,
        &world.extra.body,
        &[("C", "", "always holds(c.value <= 3)")],
    );
    let [clause] = clauses.as_slice() else {
        panic!("one declared clause");
    };
    let bound = Letters {
        atom: |_| Some(true),
    };
    let outcome = run_in(
        &world,
        &package,
        &["c"],
        ModelCheckItem::Clause {
            clause,
            letters: &bound,
        },
        None,
        ModelCheckLimits::default(),
        UNLIMITED,
    )
    .expect("checked");
    assert!(matches!(
        outcome,
        ModelCheckOutcome::Undecided {
            cause: UndecidedCause::NoInitialState,
            stats,
        } if stats.product_states == 0
    ));
}

/// FR-126 "Determinism": two runs of one request give equal outcomes and
/// equal counterexamples.
#[trace("TC-521")]
#[test]
fn two_runs_give_equal_outcomes() {
    let world = self::world("", &[&[("a", 0), ("b", 1)]]);
    let once = || {
        run(
            &world,
            &["a", "b"],
            ModelCheckItem::DeadlockFreedom,
            None,
            ModelCheckLimits::default(),
            UNLIMITED,
        )
        .expect("checked")
    };
    let first = once();
    let second = once();
    assert_eq!(first.stats(), second.stats());
    match (&first, &second) {
        (
            ModelCheckOutcome::Violated {
                counterexample: first,
                ..
            },
            ModelCheckOutcome::Violated {
                counterexample: second,
                ..
            },
        ) => {
            assert_eq!(first.initial_state, second.initial_state);
            assert_eq!(first.kind, second.kind);
            assert_eq!(first.prefix, second.prefix);
            assert_eq!(first.over_binding, second.over_binding);
            assert_eq!(first.fairness, second.fairness);
            assert_eq!(first.lasso, second.lasso);
            assert_eq!(first.blocked, second.blocked);
            assert_eq!(first.refinement, second.refinement);
            assert_eq!(first.final_delay, second.final_delay);
            assert_eq!(first.closure_stutters, second.closure_stutters);
        }
        (
            ModelCheckOutcome::Holds {
                certificate: first, ..
            },
            ModelCheckOutcome::Holds {
                certificate: second,
                ..
            },
        ) => assert_eq!(first, second),
        (first, second) => panic!("same request changed outcome variant: {first:?} vs {second:?}"),
    }
}

/// Run the deadlock item over `world` with `universes` in place of the
/// subject's universe and `proof_bounds` beside it, under `meter`.
fn run_with(
    world: &World,
    universes: Vec<PopulationUniverse>,
    proof_bounds: Vec<ProofBound>,
    meter: ScalarLimits,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    let mut subject = subject(
        &world.package,
        &world.documents,
        world.initial.clone(),
        &["c"],
        meter,
    );
    subject.simulation.universes = universes;
    subject.proof_bounds = proof_bounds;
    check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            subject,
            temporal_clock_selections: &[],
            item: ModelCheckItem::DeadlockFreedom,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &Cancel::new(),
    )
}

fn system_without_universe(world: &World) -> ModelSystem<'_> {
    let mut simulation = subject(
        &world.package,
        &world.documents,
        world.initial.clone(),
        &["c"],
        UNLIMITED,
    )
    .simulation;
    simulation.universes = Vec::new();
    ModelSystem::new(simulation).expect("the subject admits")
}

fn unbounded_roots(refusal: &ModelCheckRefusal) -> Vec<(DomainKey, DomainKind)> {
    match refusal {
        ModelCheckRefusal::RequiresBound(bound) => bound
            .domains
            .as_ref()
            .expect("generic unbounded domains")
            .iter()
            .map(|(key, kind)| (key.clone(), kind))
            .collect(),
        other => panic!("not RequiresBound: {other:?}"),
    }
}

/// FR-336-AC-2: a population root with no universe is refused
/// `RequiresBound` naming it, before any state is sampled -- a zero meter,
/// which stops any exploration, changes nothing. This covers the refusal
/// half of FR-336-AC-2 only: its "explores and returns FR-126-AC-1's
/// outcome" half needs `Holds` over 15 product states for `always
/// eventually`, which EN-1 refuses as `FormNotDecided` yet, so the AC is
/// not tagged.
#[trace("TC-846")]
#[test]
fn a_population_with_no_universe_is_refused_before_exploring() {
    let world = self::world("", &[&[("c", 0)]]);
    let refusal = run_with(&world, Vec::new(), Vec::new(), ZERO).expect_err("no universe");
    let roots = unbounded_roots(&refusal);
    assert_eq!(roots.len(), 1, "{roots:?}");
    assert_eq!(roots[0].1, DomainKind::Population);
    let held: Vec<_> = system_without_universe(&world)
        .domains()
        .into_iter()
        .filter(|(_, value_type)| matches!(value_type, ValueType::Population(_)))
        .collect();
    let [(population, _)] = held.as_slice() else {
        panic!("one population root: {held:?}");
    };
    assert_eq!(
        roots[0].0,
        DomainKey::Node {
            node: population.clone(),
            path: Vec::new()
        }
    );

    let outcome = run_with(&world, universe(&["c"]), Vec::new(), UNLIMITED)
        .expect("a universe makes the root finite");
    assert!(
        matches!(
            &outcome,
            ModelCheckOutcome::Violated { .. } | ModelCheckOutcome::Holds { .. }
        ),
        "{outcome:?}"
    );
}

/// FR-336-AC-3: an unranged `Integer` parameter is refused naming that
/// root with or without a `ProofBound` on it; declared `Int[0, 3]` it
/// explores.
#[trace("TC-846", "FR-336-AC-3")]
#[test]
fn a_proof_bound_does_not_make_an_unranged_parameter_finite() {
    let world = world_with(document(true), CONTRACT, &[&[("c", 0)]]);
    let bare = run_with(&world, universe(&["c"]), Vec::new(), UNLIMITED).expect_err("unranged");
    let roots = unbounded_roots(&bare);
    assert_eq!(roots.len(), 1, "{roots:?}");
    assert_eq!(roots[0].1, DomainKind::Integer);

    let range =
        FiniteBound::integer_range(Integer::from(0_i64), Integer::from(3_i64)).expect("a range");
    let proof = ProofBound::new(roots[0].0.clone(), Some(DomainKind::Integer), range)
        .expect("an integer range pairs with an integer domain");
    let bounded = run_with(&world, universe(&["c"]), vec![proof], UNLIMITED)
        .expect_err("a proof bound is not a universe");
    assert_eq!(unbounded_roots(&bounded), roots);

    let world = world_with(document_with_ranged_parameter(), CONTRACT, &[&[("c", 0)]]);
    let outcome =
        run_with(&world, universe(&["c"]), Vec::new(), UNLIMITED).expect("Int[0, 3] is finite");
    assert!(
        matches!(
            &outcome,
            ModelCheckOutcome::Violated { .. } | ModelCheckOutcome::Holds { .. }
        ),
        "{outcome:?}"
    );
}
