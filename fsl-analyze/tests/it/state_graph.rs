// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-166, FR-167 and FR-168 over ADR-022 §7's worked examples
//! (`crate::graph_world`): phase 0 walks, the one exploration and its open
//! nodes, and the decision of each state-graph item instance.
//!
//! Every expected state, path and count is computed here independently of
//! the engine: from a breadth-first enumeration of the subject's
//! `ModelSystem` written in this file, and from each world's arithmetic.
//! Each expected path is re-executed against `ModelSystem` step by step.
//!
//! The suite also replays selected witnesses through FR-170. It does not
//! cover the terminal record each outcome settles to (FR-169).

use filament_checked::model::state_graph::{StateGraphForm, StateGraphFormView};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::PathBuf;
use std::sync::Mutex;

use filament_exact::{Cancel, CancelCause, ObjectReference};
use fsl_analyze::model_check::{
    check_state_graph, inject_spill_failure_once, FingerprintBits, FingerprintOptions,
    FingerprintSeed, GraphEdge, ModelCheckRefusal, SettledStateGraphRun, StateGraphItem,
    StateGraphNodeIndex, StateGraphRequest, StateGraphRun,
};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    ModelSimState, ModelSystem, PredicateReading, TerminalClass, TerminalModel,
};
use fsl_eval::simulation::StateKey;
use fsl_eval::simulation::{StopReason, TransitionSystem};
use fsl_replay::{
    CounterexampleKind, DisagreementCause, GraphEvidence, GraphReplaySettlement, GraphUndefined,
    GraphWitness, IncompleteCause, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome, ModelPath,
    ModelStep, OpenCause, ReplayLimits, RunEnd, SettlementBasis, StateGraphOutcome, TerminalValue,
    WitnessSource, DEFAULT_MAX_WALK_STEPS, DEFAULT_WITNESS_SAMPLES, DEFAULT_WITNESS_SEED,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

fn copy_path(path: &ModelPath) -> ModelPath {
    path.copy_within(fixture_bounds(), fixture_storage())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

fn copy_steps(steps: &[ModelStep]) -> Vec<ModelStep> {
    steps
        .iter()
        .map(|step| {
            step.copy_within(fixture_bounds(), fixture_storage())
                .unwrap_or_else(|stop| std::panic::panic_any(stop))
        })
        .collect()
}

/// Keep a replay's typed Stop visible when a caller expects a semantic
/// refusal or a completed replay.
pub(crate) fn preserve_replay_stop<T>(
    result: Result<T, fsl_replay::ReplayRefusal>,
) -> Result<T, fsl_replay::ReplayRefusal> {
    match result {
        Err(fsl_replay::ReplayRefusal::Stopped(stop)) => std::panic::panic_any(stop),
        other => other,
    }
}

static SPILL_TEST_LOCK: Mutex<()> = Mutex::new(());
use filament_checked::model::state_graph::PredicateRole;
use ix_trace_rs::trace;

use crate::graph_world::{
    config_kernel_world, config_kernel_world_over, config_replayable_kernel_world, config_version,
    config_world, config_world_over, counter_kernel_world, detour_world, fork_world, game_world,
    job_world, job_world_with_claims, ladder_world, por_reachestwo_world, Field, Model, Operation,
    World, CAN_STILL_WIN, DIVIDES, REACHES_THREE, REACHES_TWO,
};

#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/state_graph_fixtures.rs"]
mod state_graph_fixtures;
pub(crate) use state_graph_fixtures::{
    assert_graph_locus_fields, assert_incomplete_fields, assert_terminal_fields,
};

#[path = "state_graph/evidence_reader.rs"]
mod evidence_reader;
#[path = "state_graph/false_claim.rs"]
mod false_claim;
#[path = "state_graph/replay_contracts.rs"]
pub(crate) mod replay_contracts;
#[path = "state_graph/replay_route_rules.rs"]
pub(crate) mod replay_route_rules;

pub(crate) const AB: &[&str] = &["a", "b"];

pub(crate) fn run(
    request: StateGraphRequest<'_>,
    _output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> StateGraphRun {
    check_state_graph(request, &mut crate::route::TestRoot::new().exec())
        .expect("the subject is checked")
}

pub(crate) fn assert_end_fields(
    actual: &RunEnd,
    expected: &RunEnd,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    fn stopped(end: &RunEnd) -> Option<&fsl_foundation::stop_record::StopRecord> {
        match end {
            RunEnd::Completed => None,
            RunEnd::Stopped(stop) => Some(stop),
            RunEnd::StoppedShared { stop } => Some(stop.as_ref()),
            RunEnd::Incomplete(_) | RunEnd::IncompleteShared { .. } => None,
        }
    }
    match (stopped(actual), stopped(expected)) {
        (None, None) => {}
        (Some(actual), Some(expected)) => {
            assert_eq!(actual.cause, expected.cause);
            assert_eq!(actual.setting, expected.setting);
            assert_eq!(actual.bound, expected.bound);
            assert_eq!(actual.needed, expected.needed);
            assert_eq!(actual.location, expected.location);
            assert_eq!(actual.call_stack, expected.call_stack);
            assert_eq!(actual.position, expected.position);
            assert_eq!(actual.steps, expected.steps);
            let _ = owner;
        }
        _ => panic!("completed and stopped ends must remain distinct"),
    }
}

pub(crate) fn assert_outcome_fields(
    actual: &StateGraphOutcome,
    expected: &StateGraphOutcome,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    match (actual, expected) {
        (
            StateGraphOutcome::Witnessed {
                paths: ap,
                certificate: ac,
            },
            StateGraphOutcome::Witnessed {
                paths: ep,
                certificate: ec,
            },
        ) => {
            assert_eq!(ap, ep);
            assert_eq!(ac, ec);
        }
        (
            StateGraphOutcome::WitnessedUnchecked {
                paths: ap,
                end: ae,
                open: ao,
            },
            StateGraphOutcome::WitnessedUnchecked {
                paths: ep,
                end: ee,
                open: eo,
            },
        ) => {
            assert_eq!(ap, ep);
            assert_eq!(ao, eo);
            assert_end_fields(ae, ee, owner);
        }
        (
            StateGraphOutcome::Trapped { stem: actual },
            StateGraphOutcome::Trapped { stem: expected },
        ) => assert_eq!(actual, expected),
        (
            StateGraphOutcome::PathPair {
                stem: as_,
                first: af,
                second: at,
            },
            StateGraphOutcome::PathPair {
                stem: es,
                first: ef,
                second: et,
            },
        ) => {
            assert_eq!(as_, es);
            assert_eq!(af, ef);
            assert_eq!(at, et);
        }
        (
            StateGraphOutcome::Holds {
                certificate: actual,
            },
            StateGraphOutcome::Holds {
                certificate: expected,
            },
        ) => assert_eq!(actual, expected),
        (
            StateGraphOutcome::HoldsReduced {
                reductions: ar,
                witnesses: aw,
            },
            StateGraphOutcome::HoldsReduced {
                reductions: er,
                witnesses: ew,
            },
        ) => {
            assert_eq!(ar, er);
            assert_eq!(aw, ew);
        }
        (
            StateGraphOutcome::FingerprintComplete {
                fingerprint_bits: ab,
                fingerprint_seed: as_,
                fingerprint_key_inputs: ai,
            },
            StateGraphOutcome::FingerprintComplete {
                fingerprint_bits: eb,
                fingerprint_seed: es,
                fingerprint_key_inputs: ei,
            },
        ) => {
            assert_eq!(ab, eb);
            assert_eq!(as_, es);
            assert_eq!(ai, ei);
        }
        (
            StateGraphOutcome::ReductionNotPreserving {
                reduction: ar,
                form: af,
            },
            StateGraphOutcome::ReductionNotPreserving {
                reduction: er,
                form: ef,
            },
        ) => {
            assert_eq!(ar, er);
            assert_eq!(af, ef);
        }
        (
            StateGraphOutcome::NoDecision { end: ae, open: ao },
            StateGraphOutcome::NoDecision { end: ee, open: eo },
        ) => {
            assert_eq!(ao, eo);
            assert_end_fields(ae, ee, owner);
        }
        (
            StateGraphOutcome::Undefined {
                stem: as_,
                undefined: au,
            },
            StateGraphOutcome::Undefined {
                stem: es,
                undefined: eu,
            },
        ) => {
            assert_eq!(as_, es);
            assert_eq!(au, eu);
        }
        (StateGraphOutcome::NoInitialState, StateGraphOutcome::NoInitialState)
        | (StateGraphOutcome::NoInstance, StateGraphOutcome::NoInstance) => {}
        _ => panic!("the native state-graph decision variant must match"),
    }
}

pub(crate) fn assert_item_fields(
    actual: &[Vec<fsl_replay::StateGraphInstanceOutcome>],
    expected: &[Vec<fsl_replay::StateGraphInstanceOutcome>],
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.len(), expected.len());
    for (actual, expected) in actual.iter().zip(expected) {
        assert_eq!(actual.len(), expected.len());
        for (actual, expected) in actual.iter().zip(expected) {
            assert_eq!(actual.over, expected.over);
            assert_eq!(actual.sampled, expected.sampled);
            assert_eq!(actual.walks_stopped, expected.walks_stopped);
            assert_eq!(actual.boundary_states, expected.boundary_states);
            assert_outcome_fields(&actual.outcome, &expected.outcome, owner);
        }
    }
}

pub(crate) fn assert_graph_fields(
    actual: &fsl_analyze::model_check::ExploredStateGraph,
    expected: &fsl_analyze::model_check::ExploredStateGraph,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    use fsl_eval::simulation::model::{ClauseOutcome, PredicateReading};
    assert_eq!(actual.nodes.len(), expected.nodes.len());
    for (actual, expected) in actual.nodes.iter().zip(&expected.nodes) {
        assert_eq!(actual.key, expected.key);
        assert_eq!(actual.identity, expected.identity);
        assert_eq!(actual.depth, expected.depth);
        assert_eq!(actual.labels.len(), expected.labels.len());
        for (actual, expected) in actual.labels.iter().zip(&expected.labels) {
            assert_eq!(actual.item, expected.item);
            assert_eq!(actual.instance, expected.instance);
            assert_eq!(actual.role, expected.role);
            match (&actual.reading, &expected.reading) {
                (PredicateReading::True, PredicateReading::True)
                | (PredicateReading::False, PredicateReading::False) => {}
                (
                    PredicateReading::Undefined {
                        cause: ac,
                        location: al,
                    },
                    PredicateReading::Undefined {
                        cause: ec,
                        location: el,
                    },
                ) => {
                    assert_eq!(ac, ec);
                    assert_eq!(al, el);
                }
                (PredicateReading::Refused(actual), PredicateReading::Refused(expected)) => {
                    match (actual.as_ref(), expected.as_ref()) {
                        (
                            ClauseOutcome::Allocation {
                                requested: ar,
                                location: al,
                            },
                            ClauseOutcome::Allocation {
                                requested: er,
                                location: el,
                            },
                        ) => {
                            assert_eq!(ar, er);
                            assert_eq!(al, el);
                        }
                        (
                            ClauseOutcome::KernelUndefined(actual),
                            ClauseOutcome::KernelUndefined(expected),
                        ) => assert_eq!(actual, expected),
                        (
                            ClauseOutcome::KernelRefused(actual),
                            ClauseOutcome::KernelRefused(expected),
                        ) => assert_eq!(actual, expected),
                        (
                            ClauseOutcome::FamilyUndefined(actual),
                            ClauseOutcome::FamilyUndefined(expected),
                        ) => assert_eq!(actual, expected),
                        (
                            ClauseOutcome::FamilyRefused(actual),
                            ClauseOutcome::FamilyRefused(expected),
                        )
                        | (ClauseOutcome::Stopped(actual), ClauseOutcome::Stopped(expected)) => {
                            assert_eq!(actual, expected)
                        }
                        (
                            ClauseOutcome::KernelStopped(actual),
                            ClauseOutcome::KernelStopped(expected),
                        ) => assert_eq!(actual, expected),
                        (ClauseOutcome::NotBoolean, ClauseOutcome::NotBoolean) => {}
                        (
                            ClauseOutcome::FamilyIncomplete(actual),
                            ClauseOutcome::FamilyIncomplete(expected),
                        ) => assert!(
                            fsl_foundation::runtime_value_path::semantic_incomplete_equal(
                                actual,
                                expected,
                                fixture_bounds(),
                                fixture_storage(),
                                owner
                            )
                            .unwrap_or_else(|failure| std::panic::panic_any(failure))
                        ),
                        _ => panic!("the native predicate refusal variants must match"),
                    }
                }
                _ => panic!("the native predicate reading variants must match"),
            }
        }
    }
    assert_eq!(actual.edges, expected.edges);
    assert_eq!(actual.open, expected.open);
    assert_eq!(actual.stats, expected.stats);
    assert_eq!(actual.fingerprint, expected.fingerprint);
    assert_eq!(actual.transitions(), expected.transitions());
    assert_eq!(actual.initial(), expected.initial());
    let handles = actual
        .initial()
        .iter()
        .copied()
        .chain(
            actual
                .edges
                .iter()
                .flat_map(|edge| [edge.source, edge.target]),
        )
        .chain(actual.open.keys().copied());
    for node in handles {
        assert_eq!(
            actual.outgoing(node).count(),
            expected.outgoing(node).count()
        );
        for (actual, expected) in actual.outgoing(node).zip(expected.outgoing(node)) {
            assert_eq!(actual, expected);
        }
    }
    assert_end_fields(&actual.end, &expected.end, owner);
}

pub(crate) fn assert_model_outcome_fields(
    actual: &fsl_replay::ModelCheckOutcome,
    expected: &fsl_replay::ModelCheckOutcome,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    use fsl_replay::ModelCheckOutcome as Outcome;
    assert_eq!(actual.stats(), expected.stats());
    match (actual, expected) {
        (
            Outcome::Holds {
                certificate: actual,
                ..
            },
            Outcome::Holds {
                certificate: expected,
                ..
            },
        ) => assert_eq!(actual, expected),
        (
            Outcome::HoldsReduced {
                reductions: actual, ..
            },
            Outcome::HoldsReduced {
                reductions: expected,
                ..
            },
        ) => assert_eq!(actual, expected),
        (
            Outcome::FingerprintComplete {
                fingerprint_bits: ab,
                fingerprint_seed: as_,
                fingerprint_key_inputs: ai,
                ..
            },
            Outcome::FingerprintComplete {
                fingerprint_bits: eb,
                fingerprint_seed: es,
                fingerprint_key_inputs: ei,
                ..
            },
        ) => {
            assert_eq!(ab, eb);
            assert_eq!(as_, es);
            assert_eq!(ai, ei);
        }
        (
            Outcome::Reduction { cause: actual, .. },
            Outcome::Reduction {
                cause: expected, ..
            },
        ) => assert_eq!(actual, expected),
        (
            Outcome::Memory { cause: actual, .. },
            Outcome::Memory {
                cause: expected, ..
            },
        ) => assert_eq!(actual, expected),
        (
            Outcome::RecoveryView {
                predicate: actual, ..
            },
            Outcome::RecoveryView {
                predicate: expected,
                ..
            },
        ) => assert_eq!(actual, expected),
        (
            Outcome::Violated {
                counterexample: actual,
                ..
            },
            Outcome::Violated {
                counterexample: expected,
                ..
            },
        ) => assert_eq!(actual, expected),
        (
            Outcome::RefutedIgnoringConstraints { .. },
            Outcome::RefutedIgnoringConstraints { .. },
        ) => {}
        (
            Outcome::BoundReached { depth: actual, .. },
            Outcome::BoundReached {
                depth: expected, ..
            },
        ) => assert_eq!(actual, expected),
        (
            Outcome::Undecided { cause: actual, .. },
            Outcome::Undecided {
                cause: expected, ..
            },
        ) => assert_eq!(actual, expected),
        (Outcome::Stopped { stop: actual, .. }, Outcome::Stopped { stop: expected, .. }) => {
            assert_eq!(actual, expected);
        }
        (
            Outcome::StoppedShared { stop: actual, .. },
            Outcome::StoppedShared { stop: expected, .. },
        ) => {
            assert_eq!(actual.as_ref().as_ref(), expected.as_ref().as_ref());
        }
        (Outcome::Stopped { stop: actual, .. }, Outcome::StoppedShared { stop: expected, .. }) => {
            assert_eq!(actual, expected.as_ref().as_ref())
        }
        (Outcome::StoppedShared { stop: actual, .. }, Outcome::Stopped { stop: expected, .. }) => {
            assert_eq!(actual.as_ref().as_ref(), expected)
        }
        _ => panic!("the native model outcome variants must match"),
    }
}

pub(crate) fn assert_run_fields(
    actual: &StateGraphRun,
    expected: &StateGraphRun,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_graph_fields(&actual.graph, &expected.graph, owner);
    assert_item_fields(&actual.items, &expected.items, owner);
    assert_eq!(actual.seed, expected.seed);
    assert_eq!(actual.phase_zero_started, expected.phase_zero_started);
    assert_eq!(actual.exploration_started, expected.exploration_started);
    assert_eq!(
        actual.fingerprint_key_inputs,
        expected.fingerprint_key_inputs
    );
    match (&actual.deadlock, &expected.deadlock) {
        (Some(actual), Some(expected)) => assert_model_outcome_fields(actual, expected, owner),
        (None, None) => {}
        _ => panic!("the deadlock item presence must match"),
    }
}

pub(crate) fn assert_optional_end_fields(
    actual: &Option<RunEnd>,
    expected: &Option<RunEnd>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    match (actual, expected) {
        (Some(actual), Some(expected)) => assert_end_fields(actual, expected, owner),
        (None, None) => {}
        _ => panic!("the native terminal end presence must match"),
    }
}

pub(crate) fn assert_deadlock_fields(
    actual: &Option<ModelCheckOutcome>,
    expected: &Option<ModelCheckOutcome>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    match (actual, expected) {
        (Some(actual), Some(expected)) => assert_model_outcome_fields(actual, expected, owner),
        (None, None) => {}
        _ => panic!("the native deadlock outcome presence must match"),
    }
}

pub(crate) fn assert_certificate_fields(
    actual: &fsl_replay::TemporalCertificateCheck,
    expected: &fsl_replay::TemporalCertificateCheck,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    use fsl_replay::TemporalCertificateCheck as Check;
    match (actual, expected) {
        (Check::Accepted, Check::Accepted) => {}
        (Check::Rejected(actual), Check::Rejected(expected)) => {
            assert_eq!(actual.rule, expected.rule);
            assert_graph_locus_fields(&actual.at, &expected.at);
        }
        (Check::Stopped(actual), Check::Stopped(expected)) => {
            assert_incomplete_fields(actual, expected, owner)
        }
        (Check::FamilyIncomplete(actual), Check::FamilyIncomplete(expected)) => assert!(
            fsl_foundation::runtime_value_path::semantic_incomplete_equal(
                actual,
                expected,
                fixture_bounds(),
                fixture_storage(),
                owner
            )
            .unwrap_or_else(|failure| std::panic::panic_any(failure))
        ),
        (
            Check::MemoryBoundReached {
                bound: ab,
                states: ac,
            },
            Check::MemoryBoundReached {
                bound: eb,
                states: ec,
            },
        ) => {
            assert_eq!(ab, eb);
            assert_eq!(ac, ec);
        }
        (
            Check::InstanceBoundReached {
                bound: ab,
                states: ac,
            },
            Check::InstanceBoundReached {
                bound: eb,
                states: ec,
            },
        ) => {
            assert_eq!(ab, eb);
            assert_eq!(ac, ec);
        }
        _ => panic!("the native checker status must match its original control"),
    }
}

pub(crate) fn system<'w>(world: &'w World, keys: &[&str]) -> ModelSystem<'w> {
    ModelSystem::new(
        world.subject(keys).simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits")
}

fn assert_sample_trace_fields(
    system: &ModelSystem<'_>,
    actual: &fsl_eval::simulation::Trace<
        filament_semantic_value::model_transition::ModelTransition,
        fsl_eval::simulation::model::ModelFinding,
    >,
    expected: &fsl_eval::simulation::Trace<
        filament_semantic_value::model_transition::ModelTransition,
        fsl_eval::simulation::model::ModelFinding,
    >,
) {
    assert_eq!(actual.initial, expected.initial);
    assert_eq!(actual.steps, expected.steps);
    assert_eq!(actual.provenance, expected.provenance);
    assert_eq!(actual.findings.len(), expected.findings.len());
    for (actual, expected) in actual.findings.iter().zip(&expected.findings) {
        assert_eq!(actual.state, expected.state);
        assert_eq!(actual.depth, expected.depth);
        assert!(system
            .findings_equal(
                &actual.findings,
                &expected.findings,
                fixture_bounds(),
                fixture_storage()
            )
            .expect("the original model request funds complete typed finding comparison"));
    }
}

/// Canonical expansion reuse preserves every draw, ordinal, state key,
/// finding position and provenance of the public model sampler.
#[trace("FR-166-AC-1", "FR-166-AC-3", "FR-166-AC-4")]
#[test]
fn keyed_model_walks_preserve_the_seeded_trace_and_step_limit() {
    use fsl_eval::simulation::model::{
        sample_model_walk, sample_model_walk_keyed, ModelWalkSettings, WalkMemo,
    };
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let system = system(&world, AB);
    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "filament",
        "filament.simulation.sampler/v1",
    )
    .expect("sampler");
    let memo = WalkMemo::new();
    let root = crate::route::TestRoot::new();
    for (seed, trace) in [(0, 0), (7, 3)] {
        let ordinary = sample_model_walk(
            &system,
            0,
            fsl_eval::simulation::BOUND_POSITIONS,
            &sampler,
            seed,
            trace,
            12,
            None,
            |_| false,
            &mut root.exec(),
        )
        .expect("ordinary walk");
        let keyed = sample_model_walk_keyed(
            &system,
            0,
            ModelWalkSettings {
                position_limit: fsl_eval::simulation::BOUND_POSITIONS,
                sampler: &sampler,
                seed,
                trace,
                max_steps: 12,
            },
            &memo,
            |_, _| false,
            &mut root.exec(),
        )
        .expect("keyed walk");
        assert_sample_trace_fields(&system, &keyed, &ordinary);
        assert_eq!(keyed.steps.len(), 12);
        assert_eq!(
            keyed.provenance.as_ref().expect("provenance").stopped,
            StopReason::StepLimit
        );
    }
}

/// Cancellation on both misses and hits stops before a transition is
/// selected.
#[trace("FR-166-AC-1", "FR-166-AC-4")]
#[test]
fn keyed_model_walks_observe_cancellation() {
    use fsl_eval::simulation::model::{
        sample_model_walk, sample_model_walk_keyed, ModelWalkSettings, WalkMemo,
    };
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "filament",
        "filament.simulation.sampler/v1",
    )
    .expect("sampler");
    let system = ModelSystem::new(
        world.subject(AB).simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    let memo = WalkMemo::new();
    let cancel = Cancel::new();
    let settings = || ModelWalkSettings {
        position_limit: fsl_eval::simulation::BOUND_POSITIONS,
        sampler: &sampler,
        seed: 7,
        trace: 3,
        max_steps: 12,
    };
    let ordinary = sample_model_walk(
        &system,
        0,
        fsl_eval::simulation::BOUND_POSITIONS,
        &sampler,
        7,
        3,
        12,
        None,
        |_| false,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("ordinary walk");
    let keyed = sample_model_walk_keyed(
        &system,
        0,
        settings(),
        &memo,
        |_, _| false,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("keyed walk");
    assert_sample_trace_fields(&system, &keyed, &ordinary);
    assert_eq!(keyed.steps.len(), 12);

    // A zero-byte cache cannot retain an ordered expansion. The keyed walk
    // must still use the freshly computed expansion and match ordinary
    // expansion for the same seeded trace.
    let fallback_memo = WalkMemo::with_bound(0);
    let fallback = sample_model_walk_keyed(
        &system,
        0,
        settings(),
        &fallback_memo,
        |_, _| false,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("a full memo falls back to ordinary expansion");
    assert_sample_trace_fields(&system, &fallback, &ordinary);
    assert_eq!(fallback.steps.len(), 12);

    cancel.cancel(CancelCause::Requested);
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel);
    let mut ctx = fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage());
    match sample_model_walk_keyed(&system, 0, settings(), &memo, |_, _| false, &mut ctx) {
        Ok(stopped) => {
            assert!(stopped.steps.is_empty());
            assert!(matches!(
                stopped.provenance.expect("provenance").stopped,
                StopReason::Stopped(code) if code.code() == "cancelled"
            ));
        }
        Err(fsl_eval::simulation::NotSimulated::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::Cancelled => {}
        other => panic!("expected a requested interruption: {other:?}"),
    }
}

/// Every reachable state of `world` over universe `keys`, by breadth-first
/// enumeration of its `ModelSystem`, with its state key, and the
/// number of edges.
pub(crate) fn reachable(
    world: &World,
    keys: &[&str],
) -> (BTreeMap<StateKey, ModelSimState>, usize) {
    let system = system(world, keys);
    let mut seen = BTreeMap::new();
    let mut edges = 0;
    let mut queue: VecDeque<ModelSimState> = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .into();
    while let Some(state) = queue.pop_front() {
        let (bytes, _) = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::route::TestRoot::new().exec(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        let state_key = StateKey::from_canonical_bytes(bytes);
        if seen.contains_key(&state_key) {
            continue;
        }
        let expansion = system
            .successors(&state, &mut crate::route::TestRoot::new().exec())
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        edges += expansion.successors.len();
        queue.extend(expansion.successors.into_iter().map(|(_, next)| next));
        seen.insert(state_key, state);
    }
    (seen, edges)
}

/// FR-165-AC-1 (TC-590): the §7.2 Game and §7.3 Job domain packages reach
/// S3 with their reference state-graph forms, covering the enum and multiple
/// field predicates that the ConfigVersion fixture does not exercise.
#[trace("TC-590", "FR-165-AC-1")]
#[test]
fn game_and_job_state_graph_claims_check_at_s3() {
    let game = game_world(false, false, CAN_STILL_WIN);
    assert!(matches!(
        game.claim("CanStillWin").form().view(),
        StateGraphFormView::AlwaysPossible { from, target }
            if from.is_constant_true()
                && target.body().is_some_and(|body| body.value_type() == &filament_exact::ValueType::Boolean)
    ));

    let job = job_world(false, false);
    assert!(matches!(
        job.claim("InOneWay").form().view(),
        StateGraphFormView::UniquePath { from, to }
            if from.body().is_some_and(|body| body.value_type() == &filament_exact::ValueType::Boolean)
                && to.body().is_some_and(|body| body.value_type() == &filament_exact::ValueType::Boolean)
    ));
}

/// FR-167-AC-4 (TC-592): the engine rejects partial-order reduction for a
/// unique-path claim before it expands the subject.
#[trace("TC-592", "FR-167-AC-4")]
#[test]
fn partial_order_reduction_refuses_unique_path_before_expansion() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let job = job_world(false, false);
    let mut request = job.request(&["j"], vec![job.item("InOneWay")], no_samples());
    request.reductions.partial_order = true;

    let mut result = run(request, &mut graph_output_owner);
    assert!(
        result.graph.nodes.is_empty(),
        "the refusal precedes expansion"
    );
    assert!(matches!(
        result.items[0][0].outcome,
        StateGraphOutcome::ReductionNotPreserving {
            reduction: fsl_foundation::ReductionKind::PartialOrder,
            form: fsl_replay::StateGraphPropertyForm::UniquePath,
        }
    ));
}

/// FR-167-AC-4 (TC-592): the symmetry row also rejects a unique-path claim
/// before expansion.
#[trace("TC-592", "FR-167-AC-4")]
#[test]
fn symmetry_reduction_refuses_unique_path_before_expansion() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = crate::graph_world::symmetric_config_world_over(
        "",
        "unique path Once using v over (c: Config::ConfigVersion) from (c.versionNumber = 0) to (c.versionNumber = 2);\n",
        &["a", "b", "c"],
        &[vec![0, 0, 0]],
    );
    let mut request = world.request(&["a", "b", "c"], vec![world.item("Once")], no_samples());
    request
        .reductions
        .symmetry
        .push(fsl_route::reductions::SymmetryDeclaration {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            classes: vec![vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]],
        });

    let mut result = run(request, &mut graph_output_owner);
    assert!(
        result.graph.nodes.is_empty(),
        "the refusal precedes expansion"
    );
    assert!(matches!(
        result.items[0][0].outcome,
        StateGraphOutcome::ReductionNotPreserving {
            reduction: fsl_foundation::ReductionKind::Symmetry,
            form: fsl_replay::StateGraphPropertyForm::UniquePath,
        }
    ));
}

/// FR-167-AC-4 (TC-592): a rejected item is settled before expansion while a
/// possible item whose row admits POR still uses the one shared exploration.
#[trace("TC-592", "FR-167-AC-4")]
#[test]
fn partial_order_reduction_filters_claims_before_shared_exploration() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let job = job_world_with_claims(
        false,
        false,
        "possible ReachesDone using v over (j: M::Job) { j.done = 1 }\n",
    );
    let mut request = job.request(
        &["j"],
        vec![job.item("InOneWay"), job.item("ReachesDone")],
        no_samples(),
    );
    request.reductions.partial_order = true;

    let mut result = run(request, &mut graph_output_owner);
    assert!(
        !result.graph.nodes.is_empty(),
        "the admitted claim explores"
    );
    assert!(matches!(
        result.items[0][0].outcome,
        StateGraphOutcome::ReductionNotPreserving {
            reduction: fsl_foundation::ReductionKind::PartialOrder,
            form: fsl_replay::StateGraphPropertyForm::UniquePath,
        }
    ));
    assert!(matches!(
        result.items[1][0].outcome,
        StateGraphOutcome::Witnessed { .. }
    ));
}

/// FR-167 (TC-592): the real shared explorer applies an ample set and reports
/// the deadlock-freedom proof as reduced after the breadth-first revisit
/// proviso has completed the graph.
#[trace("TC-592", "FR-167-AC-4")]
#[test]
fn partial_order_reduction_is_applied_by_the_state_graph_engine() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut request = world.request(AB, Vec::new(), no_samples());
    request.deadlock_freedom = true;
    request.reductions.partial_order = true;
    let reduced = run(request, &mut graph_output_owner);

    assert!(matches!(
        reduced.deadlock,
        Some(ModelCheckOutcome::HoldsReduced { ref reductions, .. })
            if matches!(reductions.as_slice(), [fsl_replay::AppliedReduction::PartialOrder {
                proviso: fsl_replay::Proviso::BreadthFirstRevisit
            }])
    ));
}

/// FR-168-AC-14 (TC-593): a completed POR proof of `possible` is reported as
/// reduced and retains one concrete witness per initial state.
#[trace("TC-593", "FR-168-AC-14")]
#[test]
fn possible_under_por_returns_holds_reduced_with_witnesses() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = crate::graph_world::config_world_over(
        "pre CanAdvance using v on Config::ConfigVersion::attemptUpdate { self.versionNumber < 2 }\n",
        "possible Anything using v { true }\n\
         always possible AlwaysReachesTwo using v over (x: Config::ConfigVersion) { x.versionNumber = 2 }\n",
        &["a", "b", "c"],
        &[vec![0, 0, 0]],
    );
    let mut request = world.request(&["a", "b", "c"], vec![world.item("Anything")], no_samples());
    request.reductions.partial_order = true;

    let mut result = run(request, &mut graph_output_owner);
    let plain = run(
        world.request(&["a", "b", "c"], vec![world.item("Anything")], no_samples()),
        &mut graph_output_owner,
    );
    assert_eq!((plain.graph.stats.nodes, plain.graph.stats.edges), (27, 54));
    assert_eq!((result.graph.stats.nodes, result.graph.stats.edges), (7, 6));
    assert_eq!(
        result
            .graph
            .edges
            .iter()
            .filter(|edge| edge.source.index() == 0)
            .count(),
        1
    );
    let system = system(&world, &["a", "b", "c"]);
    assert_eq!(
        system
            .successors(
                &system
                    .try_initial(&mut crate::route::TestRoot::new().exec())
                    .unwrap_or_else(|stop| std::panic::panic_any(stop))[0],
                &mut crate::route::TestRoot::new().exec(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .successors
            .len(),
        3
    );
    assert!(matches!(
        result.items[0][0].outcome,
        StateGraphOutcome::HoldsReduced { ref reductions, witnesses: Some(ref paths) }
            if !reductions.is_empty() && paths.len() == 1
    ));
    let mut always = world.request(
        &["a", "b", "c"],
        vec![world.item("AlwaysReachesTwo")],
        no_samples(),
    );
    always.reductions.partial_order = true;
    let refused = run(always, &mut graph_output_owner);
    assert!(
        refused.graph.nodes.is_empty(),
        "non-preserving POR refuses before expansion"
    );
    assert!(matches!(
        refused.items[0][0].outcome,
        StateGraphOutcome::ReductionNotPreserving {
            reduction: fsl_foundation::ReductionKind::PartialOrder,
            form: fsl_replay::StateGraphPropertyForm::AlwaysPossible,
        }
    ));
}

/// FR-168-AC-14 (TC-593): a per-instance request retains the full three-key
/// subject but computes POR visibility for `x = a` alone.
#[trace("TC-593", "FR-168-AC-14")]
#[test]
fn possible_reachestwo_for_one_binding_uses_the_por_ample_set() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = por_reachestwo_world();
    let binding = ModelInstance {
        population: filament_checked::key::DeclarationKey {
            package: "test/por".to_owned(),
            node: "ix://test/por/counters".to_owned(),
        },
        key: "a".to_owned(),
    };
    let mut request = world.request(
        &["a", "b", "c"],
        vec![StateGraphItem::for_binding(
            world.claim("ReachesTwo"),
            binding.clone(),
        )],
        no_samples(),
    );
    request.reductions.partial_order = true;

    let subject_system = system(&world, &["a", "b", "c"]);
    assert_eq!(
        subject_system
            .successors(
                &subject_system
                    .try_initial(&mut crate::route::TestRoot::new().exec())
                    .unwrap_or_else(|stop| std::panic::panic_any(stop))[0],
                &mut crate::route::TestRoot::new().exec(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .successors
            .len(),
        3,
        "the unreduced root has three enabled successors"
    );
    let mut result = run(request, &mut graph_output_owner);
    let exhaustive = run(
        world.request(
            &["a", "b", "c"],
            vec![world.item("ReachesTwo")],
            no_samples(),
        ),
        &mut graph_output_owner,
    );
    assert_eq!(
        (exhaustive.graph.stats.nodes, exhaustive.graph.stats.edges),
        (27, 54)
    );
    assert_eq!((result.graph.stats.nodes, result.graph.stats.edges), (7, 6));
    assert_eq!(
        result
            .graph
            .edges
            .iter()
            .filter(|edge| edge.source.index() == 0)
            .count(),
        1,
        "the root has three enabled successors but the ample set retains one"
    );
    let [instance] = result.items[0].as_slice() else {
        panic!(
            "the request is for one bound instance: {:?}",
            result.items[0]
        )
    };
    assert_eq!(instance.over, Some(world.reference("a")));
    let StateGraphOutcome::HoldsReduced {
        reductions,
        witnesses: Some(paths),
    } = &instance.outcome
    else {
        panic!(
            "the single-bound possible claim is reduced with a witness: {:?}",
            instance.outcome
        )
    };
    assert_eq!(
        reductions,
        &[fsl_replay::AppliedReduction::PartialOrder {
            proviso: fsl_replay::Proviso::BreadthFirstRevisit,
        }]
    );
    assert_eq!(paths.len(), 1);
    assert_eq!(
        paths[0]
            .path
            .steps
            .iter()
            .map(|step| (operation(step), receiver(step)))
            .collect::<Vec<_>>(),
        [
            ("bump".to_owned(), "b".to_owned()),
            ("bump".to_owned(), "b".to_owned()),
            ("bump".to_owned(), "c".to_owned()),
            ("bump".to_owned(), "c".to_owned()),
            ("bump".to_owned(), "a".to_owned()),
            ("bump".to_owned(), "a".to_owned()),
        ]
    );
    let replayed = positions(&world, &["a", "b", "c"], &paths[0].path);
    assert_eq!(world.value(&replayed[6], "a", "v"), 2);
    for witness in paths {
        let replay = world.replay_witness(
            world.claim("ReachesTwo"),
            Some(binding.clone()),
            copy_path(&witness.path),
            witness.source.clone(),
            &["a", "b", "c"],
        );
        assert!(matches!(
            &(replay.settlement),
            fsl_replay::GraphReplaySettlement::Reproduced
        ));
        assert_eq!(replay.evaluated_predicates, [(PredicateRole::Target, true)]);
    }
}

/// FR-167-AC-6 (TC-592): state-graph exploration canonicalises roots and
/// successors under the selected symmetric population group.
#[trace("TC-592", "FR-167-AC-6")]
#[test]
fn symmetry_reduction_quotients_state_graph_and_marks_the_proof_reduced() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = crate::graph_world::symmetric_config_world_over(
        "",
        REACHES_TWO,
        &["a", "b", "c"],
        &[vec![0, 0, 0]],
    );
    let mut request = world.request(
        &["a", "b", "c"],
        vec![world.item("ReachesTwo")],
        no_samples(),
    );
    request
        .reductions
        .symmetry
        .push(fsl_route::reductions::SymmetryDeclaration {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            classes: vec![vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]],
        });

    let reduced = run(request, &mut graph_output_owner);
    let plain = run(
        world.request(
            &["a", "b", "c"],
            vec![world.item("ReachesTwo")],
            no_samples(),
        ),
        &mut graph_output_owner,
    );
    assert_eq!(reduced.graph.stats.nodes, 18);
    assert_eq!(plain.graph.stats.nodes, 27);
    assert_eq!(reduced.graph.stats.edges, 54);
    assert!(reduced
        .graph
        .edges
        .iter()
        .any(|edge| { !reduced.graph.permutation(edge).is_identity() }));
    let StateGraphOutcome::HoldsReduced {
        reductions,
        witnesses: Some(paths),
    } = &reduced.items[0][0].outcome
    else {
        panic!("the possible claim has a reduced witness")
    };
    let [fsl_replay::AppliedReduction::Symmetry {
        groups,
        orbit,
        stabiliser,
    }] = reductions.as_slice()
    else {
        panic!("symmetry is the applied reduction: {reductions:?}")
    };
    assert_eq!(groups.len(), 1);
    assert_eq!(groups[0].keys, ["a", "b", "c"]);
    assert_eq!(
        orbit.iter().map(String::as_str).collect::<Vec<_>>(),
        ["a", "b", "c"]
    );
    assert_eq!(
        stabiliser
            .iter()
            .map(|class| class.keys.iter().map(String::as_str).collect::<Vec<_>>())
            .collect::<Vec<_>>(),
        [vec!["a"], vec!["b", "c"]]
    );
    assert_eq!(paths.len(), 1);
    assert_eq!(
        names(&paths[0].path.steps),
        ["attemptUpdate", "attemptUpdate"]
    );
    assert_eq!(
        paths[0].path.steps.iter().map(receiver).collect::<Vec<_>>(),
        ["a", "a"]
    );
    let StateGraphOutcome::HoldsReduced {
        witnesses: Some(paths),
        ..
    } = &reduced.items[0][0].outcome
    else {
        unreachable!("the completed possible item has a reduced witness")
    };
    assert_eq!(
        world.value(
            &positions(&world, &["a", "b", "c"], &paths[0].path)[2],
            "a",
            "versionNumber"
        ),
        2
    );
    let bound_instance = ModelInstance {
        population: filament_checked::key::DeclarationKey {
            package: "test/config".to_owned(),
            node: "ix://test/config/config_history".to_owned(),
        },
        key: "a".to_owned(),
    };
    for witness in paths {
        let replay = world.replay_witness(
            world.claim("ReachesTwo"),
            Some(bound_instance.clone()),
            copy_path(&witness.path),
            witness.source.clone(),
            &["a", "b", "c"],
        );
        assert!(matches!(
            &(replay.settlement),
            fsl_replay::GraphReplaySettlement::Reproduced
        ));
        assert_eq!(replay.evaluated_predicates, [(PredicateRole::Target, true)]);
    }
}

/// FR-168-AC-14 (TC-593): the engine rewrites an exhaustive `Holds` result to
/// `HoldsReduced` when symmetry was selected, with no possible-only witness.
#[trace("TC-593", "FR-168-AC-14")]
#[test]
fn always_possible_under_symmetry_returns_holds_reduced_without_witnesses() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = crate::graph_world::symmetric_config_world_over(
        "",
        "always possible AlwaysReachesTwo using v over (c: Config::ConfigVersion) { c.versionNumber = 2 }\n",
        &["a", "b", "c"],
        &[vec![0, 0, 0]],
    );
    let mut request = world.request(
        &["a", "b", "c"],
        vec![world.item("AlwaysReachesTwo")],
        no_samples(),
    );
    request
        .reductions
        .symmetry
        .push(fsl_route::reductions::SymmetryDeclaration {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            classes: vec![vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]],
        });

    let mut result = run(request, &mut graph_output_owner);
    let instance = &result.items[0][0];
    assert!(
        instance.over.is_some(),
        "the claim is bound to its least representative"
    );
    assert_eq!(instance.over, Some(world.reference("a")));
    let StateGraphOutcome::HoldsReduced {
        reductions,
        witnesses: None,
    } = &instance.outcome
    else {
        panic!(
            "always possible target is reachable from every state under symmetry: {:?}",
            instance.outcome
        )
    };
    let [fsl_replay::AppliedReduction::Symmetry {
        groups,
        orbit,
        stabiliser,
    }] = reductions.as_slice()
    else {
        panic!("symmetry is the applied reduction: {reductions:?}")
    };
    assert_eq!(groups[0].keys, ["a", "b", "c"]);
    assert_eq!(
        orbit.iter().map(String::as_str).collect::<Vec<_>>(),
        ["a", "b", "c"]
    );
    assert_eq!(
        stabiliser
            .iter()
            .map(|class| class.keys.iter().map(String::as_str).collect::<Vec<_>>())
            .collect::<Vec<_>>(),
        [vec!["a"], vec!["b", "c"]]
    );
}

/// FR-168-AC-14 (TC-593): applied reductions are reported in the specified
/// symmetry-then-partial-order order when both reduce the shared graph.
#[trace("TC-593", "FR-168-AC-14")]
#[test]
fn combined_reductions_are_reported_in_canonical_order() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = crate::graph_world::symmetric_config_world_over(
        "pre CanAdvance using v on Config::ConfigVersion::attemptUpdate { self.versionNumber < 2 }\n",
        "possible Anything using v { true }\n",
        &["a", "b", "c"],
        &[vec![0, 0, 0]],
    );
    let mut request = world.request(&["a", "b", "c"], vec![world.item("Anything")], no_samples());
    request.reductions.partial_order = true;
    request
        .reductions
        .symmetry
        .push(fsl_route::reductions::SymmetryDeclaration {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            classes: vec![vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]],
        });

    let mut result = run(request, &mut graph_output_owner);
    let plain = run(
        world.request(&["a", "b", "c"], vec![world.item("Anything")], no_samples()),
        &mut graph_output_owner,
    );
    let mut symmetry_request =
        world.request(&["a", "b", "c"], vec![world.item("Anything")], no_samples());
    symmetry_request
        .reductions
        .symmetry
        .push(fsl_route::reductions::SymmetryDeclaration {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            classes: vec![vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]],
        });
    let symmetry = run(symmetry_request, &mut graph_output_owner);
    assert_eq!((plain.graph.stats.nodes, plain.graph.stats.edges), (27, 54));
    assert_eq!(
        (symmetry.graph.stats.nodes, symmetry.graph.stats.edges),
        (10, 20)
    );
    assert_eq!((result.graph.stats.nodes, result.graph.stats.edges), (7, 6));
    let StateGraphOutcome::HoldsReduced {
        witnesses: Some(paths),
        ..
    } = &result.items[0][0].outcome
    else {
        panic!("combined reductions produce a replayable witness")
    };
    assert!(!paths.is_empty());
    for witness in paths {
        let replay = world.replay_witness(
            world.claim("Anything"),
            None,
            copy_path(&witness.path),
            witness.source.clone(),
            &["a", "b", "c"],
        );
        assert!(matches!(
            &(replay.settlement),
            fsl_replay::GraphReplaySettlement::Reproduced
        ));
        assert_eq!(replay.evaluated_predicates, [(PredicateRole::Target, true)]);
    }
    assert!(matches!(
        result.items[0][0].outcome,
        StateGraphOutcome::HoldsReduced { ref reductions, .. }
            if matches!(reductions.as_slice(), [
                fsl_replay::AppliedReduction::Symmetry { .. },
                fsl_replay::AppliedReduction::PartialOrder {
                    proviso: fsl_replay::Proviso::BreadthFirstRevisit,
                },
            ])
    ));
}

/// The state at each position of `path`, re-executed from its initial
/// state: each step's post-state is the successor of its transition whose
/// state key it records.
fn positions(world: &World, keys: &[&str], path: &ModelPath) -> Vec<ModelSimState> {
    let system = system(world, keys);
    let index = usize::try_from(path.initial).expect("fits");
    let mut current = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))[index]
        .clone();
    let mut states = vec![current.clone()];
    for step in &path.steps {
        current = system
            .successors(&current, &mut crate::route::TestRoot::new().exec())
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .successors
            .into_iter()
            .find(|(transition, state)| {
                *transition == step.transition
                    && system
                        .state_key(
                            state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &crate::route::TestRoot::new().exec(),
                        )
                        .unwrap_or_else(|stop| std::panic::panic_any(stop))
                        .0
                        .as_slice()
                        == step.post_state.as_bytes()
            })
            .map(|(_, state)| state)
            .expect("the step is a successor");
        states.push(current.clone());
    }
    states
}

/// The operation name of a step's transition.
fn operation(step: &ModelStep) -> String {
    let text: serde_json::Value =
        serde_json::from_str(step.transition.operation()).expect("an identity document");
    let node = text["node"].as_str().expect("the operation's node");
    node.rsplit('/')
        .next()
        .expect("an identity path")
        .to_owned()
}

/// The receiver key a step's transition names: its reference's identity.
fn receiver(step: &ModelStep) -> String {
    fn identity(value: &serde_json::Value) -> Option<String> {
        match value {
            serde_json::Value::Object(members) => members
                .get("identity")
                .and_then(serde_json::Value::as_str)
                .map(str::to_owned)
                .or_else(|| members.values().find_map(identity)),
            serde_json::Value::Array(items) => items.iter().find_map(identity),
            _ => None,
        }
    }
    let text: serde_json::Value =
        serde_json::from_str(step.transition.receiver().expect("a receiver"))
            .expect("a reference document");
    identity(&text).expect("the reference's identity")
}

fn names(steps: &[ModelStep]) -> Vec<String> {
    steps.iter().map(operation).collect()
}

/// The operation names of the retained edges out of `node`, in canonical
/// order.
fn edge_names(run: &StateGraphRun, node: StateGraphNodeIndex) -> Vec<String> {
    run.graph
        .outgoing(node)
        .map(|edge: &GraphEdge| {
            operation(&ModelStep {
                transition: run
                    .graph
                    .transition(edge)
                    .expect("retained edge has an interned transition")
                    .clone(),
                post_state: run.graph.nodes[edge.target.index()]
                    .key
                    .clone()
                    .expect("exact graph retains canonical keys"),
                delay: None,
            })
        })
        .collect()
}

fn witnesses(outcome: &StateGraphOutcome) -> &[GraphWitness] {
    match outcome {
        StateGraphOutcome::Witnessed { paths, .. }
        | StateGraphOutcome::WitnessedUnchecked { paths, .. } => paths,
        other => panic!("expected witnesses, got {other:?}"),
    }
}

/// `(va, vb)` at each position of `path` over §7.1's world.
fn versions(world: &World, path: &ModelPath) -> Vec<(i64, i64)> {
    positions(world, AB, path)
        .iter()
        .map(|state| {
            (
                world.value(state, "a", "versionNumber"),
                world.value(state, "b", "versionNumber"),
            )
        })
        .collect()
}

/// The state key of the one reachable state where `select` holds.
fn state_key_where(
    world: &World,
    keys: &[&str],
    select: impl Fn(&ModelSimState) -> bool,
) -> StateKey {
    let (states, _) = reachable(world, keys);
    let found: Vec<_> = states
        .iter()
        .filter(|(_, state)| select(state))
        .map(|(state_key, _)| state_key.clone())
        .collect();
    assert_eq!(found.len(), 1, "one state selected");
    found[0].clone()
}

fn node_of(run: &StateGraphRun, state_key: StateKey) -> StateGraphNodeIndex {
    let index = run
        .graph
        .nodes
        .iter()
        .position(|node| node.key.as_ref() == Some(&state_key))
        .expect("the state was explored");
    nodes(run)
        .into_iter()
        .find(|node| node.index() == index)
        .expect("an explored node has a handle")
}

/// Every node handle the graph names: its initial states, its edges'
/// endpoints and its open nodes.
fn nodes(run: &StateGraphRun) -> Vec<StateGraphNodeIndex> {
    let mut all: BTreeSet<StateGraphNodeIndex> = run.graph.initial().iter().cloned().collect();
    for edge in &run.graph.edges {
        all.insert(edge.source);
        all.insert(edge.target);
    }
    all.extend(run.graph.open.keys().cloned());
    all.into_iter().collect()
}

fn max_states(limits: ModelCheckLimits, value: usize) -> ModelCheckLimits {
    let mut limits = limits;
    limits.limits.max_states = value;
    limits
}

pub(crate) fn no_samples() -> ModelCheckLimits {
    ModelCheckLimits {
        witness_samples: 0,
        ..ModelCheckLimits::default()
    }
}

/// Distinct checked operations that reach one target retain separate edge
/// occurrences in operation order, even after the state cap is reached.
#[trace("TC-3319", "FR-1097-AC-3", "FR-1097-AC-16")]
#[test]
fn graph_bfs_preserves_ordered_edges_when_distinct_operations_hit_one_row() {
    let model = Model {
        package: "test/shared-post",
        alias: "S",
        object: "State",
        population: "states",
        symmetric: false,
        fields: vec![Field {
            name: "value",
            range: Some((0, 1)),
        }],
        operations: vec![
            Operation {
                name: "first",
                modifies: &["value"],
            },
            Operation {
                name: "second",
                modifies: &["value"],
            },
        ],
    };
    let body = "post First using v on S::State::first { self.value = 1 }\n\
                post Second using v on S::State::second { self.value = 1 }\n\
                possible AtOne using v over (s: S::State) { s.value = 1 }\n";
    let initial: [(&str, &[(&str, i64)]); 1] = [("s", &[("value", 0)])];
    let world = World::new(model, body, &[&initial]);
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut first_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let mut request = world.request(
        &["s"],
        vec![world.item("AtOne")],
        max_states(no_samples(), 2),
    );
    request.max_depth = Some(1);
    let first = run(request, &mut first_output_owner);
    let mut second_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let mut request = world.request(
        &["s"],
        vec![world.item("AtOne")],
        max_states(no_samples(), 2),
    );
    request.max_depth = Some(1);
    request.spill_memory_ceiling_bytes = Some(1024);
    let second = run(request, &mut second_output_owner);

    assert_eq!(first.graph.edges, second.graph.edges);
    for result in [&first, &second] {
        assert_eq!(result.graph.stats.nodes, 2);
        assert_eq!(result.graph.transition_count(), 2);
        let [first_edge, second_edge] = result.graph.edges.as_slice() else {
            panic!("the root retains both edge occurrences");
        };
        let root = result.graph.initial()[0];
        assert_eq!(first_edge.source, root);
        assert_eq!(second_edge.source, root);
        assert_eq!(first_edge.target, second_edge.target);
        assert_eq!(edge_names(result, root), ["first", "second"]);

        let [witness] = witnesses(&result.items[0][0].outcome) else {
            panic!("the target has one witness from the root");
        };
        assert_eq!(witness.source, WitnessSource::Explored);
        assert_eq!(witness.path.initial, 0);
        let [step] = witness.path.steps.as_slice() else {
            panic!("the witness reaches the target in one step");
        };
        assert_eq!(operation(step), "first");
        assert_eq!(result.graph.transition(first_edge), Some(&step.transition));
    }
}

/// The walk budget of the tests whose walks never reach their target: an
/// unoptimized `ModelSystem` expansion of §7.1 takes milliseconds, so 64
/// walks of the published 4,096 steps per instance would take minutes. The
/// budget's reading and counting are the same at any value.
const SHORT_WALK: u64 = 32;

fn short_walks() -> ModelCheckLimits {
    ModelCheckLimits {
        max_walk_steps: SHORT_WALK,
        ..ModelCheckLimits::default()
    }
}

fn stopped_at(limit: ModelCheckLimit, value: u64) -> RunEnd {
    RunEnd::Stopped(limit.stop_record(value, None))
}

/// The steps from `start` that apply `ops` in order, each `(operation,
/// receiver)`, found by expanding `ModelSystem` directly.
fn expected_steps(
    world: &World,
    keys: &[&str],
    start: usize,
    ops: &[(&str, &str)],
) -> Vec<ModelStep> {
    let system = system(world, keys);
    let mut current = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))[start]
        .clone();
    let mut steps = Vec::new();
    for (name, key) in ops {
        let (transition, next) = system
            .successors(&current, &mut crate::route::TestRoot::new().exec())
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .successors
            .into_iter()
            .find(|(transition, _)| {
                let step = ModelStep {
                    transition: transition.clone(),
                    post_state: system
                        .state_key(
                            &current,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &crate::route::TestRoot::new().exec(),
                        )
                        .unwrap_or_else(|stop| std::panic::panic_any(stop))
                        .0
                        .into(),
                    delay: None,
                };
                operation(&step) == *name && receiver(&step) == *key
            })
            .expect("the operation is enabled");
        steps.push(ModelStep {
            transition,
            post_state: system
                .state_key(
                    &next,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &crate::route::TestRoot::new().exec(),
                )
                .unwrap_or_else(|stop| std::panic::panic_any(stop))
                .0
                .into(),
            delay: None,
        });
        current = next;
    }
    steps
}

// ---------------------------------------------------------------- FR-167

/// FR-167-AC-1: §7.1 explores to its 9 states and 18 edges, every node
/// closed; §7.2's game to 4 nodes and 3 edges in discovery order `Start`,
/// `Mid`, `Lost`, `Won`; §7.3's job to 5 nodes and 5 edges. A request with
/// `ReachesTwo`, `ReachesThree` and the deadlock-freedom item over §7.1
/// explores once: its statistics count 9 nodes, not one exploration per item.
#[trace("TC-592", "FR-167-AC-1")]
#[test]
fn each_worked_example_explores_once_to_its_graph() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(&format!("{REACHES_TWO}{REACHES_THREE}"), &[(0, 0)]);
    let items = vec![world.item("ReachesTwo"), world.item("ReachesThree")];
    let mut request = world.request(AB, items, no_samples());
    request.deadlock_freedom = true;
    let mut result = run(request, &mut graph_output_owner);
    let (states, edges) = reachable(&world, AB);
    assert_eq!((states.len(), edges), (9, 18));
    assert_eq!(result.graph.nodes.len(), 9);
    assert_eq!(result.graph.edges.len(), 18);
    assert!(result.graph.transition_count() < result.graph.edges.len());
    assert!(result
        .graph
        .edges
        .iter()
        .all(|edge| edge.permutation.is_none()));
    assert_eq!(result.graph.stats.nodes, 9);
    assert_eq!(result.graph.stats.edges, 18);
    assert!(result.graph.open.is_empty(), "{:?}", result.graph.open);
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(RunEnd::Completed),
        &mut graph_output_owner,
    );
    let keys: BTreeSet<_> = result
        .graph
        .nodes
        .iter()
        .map(|node| node.key.clone().expect("exact graph retains keys"))
        .collect();
    assert_eq!(keys, states.keys().cloned().collect());

    let game = game_world(false, false, CAN_STILL_WIN);
    let mut result = run(
        game.request(&["g"], vec![game.item("CanStillWin")], no_samples()),
        &mut graph_output_owner,
    );
    assert_eq!((result.graph.nodes.len(), result.graph.edges.len()), (4, 3));
    let (states, _) = reachable(&game, &["g"]);
    let phases: Vec<i64> = result
        .graph
        .nodes
        .iter()
        .map(|node| {
            game.value(
                &states[node.key.as_ref().expect("exact graph retains keys")],
                "g",
                "phase",
            )
        })
        .collect();
    // Start 0, Mid 1, Lost 2, Won 3.
    assert_eq!(phases, vec![0, 1, 2, 3]);
    assert!(result.graph.open.is_empty());

    let job = job_world(false, false);
    let mut result = run(
        job.request(&["j"], vec![job.item("InOneWay")], no_samples()),
        &mut graph_output_owner,
    );
    assert_eq!((result.graph.nodes.len(), result.graph.edges.len()), (5, 5));
    assert_eq!(reachable(&job, &["j"]).1, 5);
}

/// FR-167-AC-2: §7.1 under horizon 1 leaves `(1, 0)` and `(0, 1)` open,
/// `MaxDepth`, and `(0, 0)` closed, with `end` `Completed`; `max_states` 3
/// stops the run at `max_states` with every discovered unexpanded node open,
/// `NotExpanded`.
#[trace("TC-592", "FR-167-AC-2")]
#[test]
fn a_horizon_and_a_state_limit_leave_their_nodes_open() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let at = |va, vb| {
        state_key_where(&world, AB, |state| {
            world.value(state, "a", "versionNumber") == va
                && world.value(state, "b", "versionNumber") == vb
        })
    };
    let mut request = world.request(AB, vec![world.item("ReachesTwo")], no_samples());
    request.max_depth = Some(1);
    let mut result = run(request, &mut graph_output_owner);
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(RunEnd::Completed),
        &mut graph_output_owner,
    );
    let open: BTreeMap<StateKey, OpenCause> = result
        .graph
        .open
        .iter()
        .map(|(node, cause)| {
            (
                result.graph.nodes[node.index()]
                    .key
                    .clone()
                    .expect("exact graph retains keys"),
                *cause,
            )
        })
        .collect();
    assert_eq!(
        open,
        BTreeMap::from([
            (at(1, 0), OpenCause::MaxDepth),
            (at(0, 1), OpenCause::MaxDepth)
        ])
    );
    assert_eq!(result.graph.nodes.len(), 3);

    let request = world.request(
        AB,
        vec![world.item("ReachesTwo")],
        max_states(no_samples(), 3),
    );
    let mut result = run(request, &mut graph_output_owner);
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(stopped_at(ModelCheckLimit::MaxStates, 3)),
        &mut graph_output_owner,
    );
    // (0, 0) expanded to (1, 0) and (0, 1); (1, 0)'s expansion found (2, 0)
    // with the state budget spent: it and (0, 1) were never fully expanded.
    assert_eq!(result.graph.nodes.len(), 3);
    let not_expanded: Vec<usize> = result
        .graph
        .open
        .iter()
        .filter(|(_, cause)| **cause == OpenCause::NotExpanded)
        .map(|(node, _)| node.index())
        .collect();
    assert_eq!(not_expanded, vec![1, 2]);
    assert_eq!(result.graph.open.len(), 2);
}

/// FR-167-AC-2: a postcondition with no value at candidate `versionNumber`
/// 2 leaves its predecessor open, `UndecidedSuccessor`, and every other
/// reachable node is still expanded and closed.
#[trace("TC-592", "FR-167-AC-2")]
#[test]
fn an_undecided_contract_conjunction_leaves_only_its_node_open() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let guard = "post Guard using v on Config::ConfigVersion::attemptUpdate { \
                 quotient(2 - self.versionNumber) >= 1 }\n";
    let world = config_kernel_world_over(guard, REACHES_TWO, &["a"], &[vec![0]]);
    let mut result = run(
        world.request(&["a"], vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(RunEnd::Completed),
        &mut graph_output_owner,
    );
    let (states, _) = reachable(&world, &["a"]);
    assert_eq!(result.graph.nodes.len(), states.len());
    let versions: Vec<i64> = result
        .graph
        .nodes
        .iter()
        .map(|node| {
            world.value(
                &states[node.key.as_ref().expect("exact graph retains keys")],
                "a",
                "versionNumber",
            )
        })
        .collect();
    assert_eq!(versions, vec![0, 1]);
    assert_eq!(
        result
            .graph
            .open
            .iter()
            .map(|(node, cause)| (node.index(), *cause))
            .collect::<Vec<_>>(),
        vec![(1, OpenCause::UndecidedSuccessor)]
    );
}

/// FR-167-AC-3: §7.2's deadlock-freedom item is violated at `Lost` with the
/// path `play, lose`; a subject with no initial state ends every item
/// `NoInitialState`; an unbounded root refuses `RequiresBound` before any
/// node is explored.
#[trace("TC-592", "FR-167-AC-3")]
#[test]
fn the_deadlock_item_and_the_subject_refusals() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let game = game_world(false, false, CAN_STILL_WIN);
    let mut request = game.request(&["g"], vec![game.item("CanStillWin")], no_samples());
    request.deadlock_freedom = true;
    let mut result = run(request, &mut graph_output_owner);
    let mut foreign_edge = result.graph.edges[0].clone();
    foreign_edge.transition = usize::MAX;
    assert_eq!(result.graph.transition(&foreign_edge), None);
    let Some(ModelCheckOutcome::Violated { counterexample, .. }) = &result.deadlock else {
        panic!("a deadlock: {:?}", result.deadlock);
    };
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    assert_eq!(names(&counterexample.prefix), ["play", "lose"]);
    let path = ModelPath {
        initial: 0,
        steps: copy_steps(&counterexample.prefix),
    };
    let last = positions(&game, &["g"], &path).pop().expect("a state");
    assert_eq!(game.value(&last, "g", "phase"), 2);

    let mut request = game.request(&["g"], Vec::new(), no_samples());
    request.deadlock_freedom = true;
    let path_only = run(request, &mut graph_output_owner);
    assert!(path_only.graph.edges.is_empty());
    assert_eq!(path_only.graph.transition_count(), 3);
    assert_eq!(path_only.graph.stats.edges, 3);
    let Some(ModelCheckOutcome::Violated { counterexample, .. }) = &path_only.deadlock else {
        panic!("a path-only deadlock: {:?}", path_only.deadlock);
    };
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    assert_eq!(names(&counterexample.prefix), ["play", "lose"]);

    let cycling = game_world(false, true, "");
    let mut request = cycling.request(&["g"], Vec::new(), no_samples());
    request.deadlock_freedom = true;
    let path_only = run(request, &mut graph_output_owner);
    assert_eq!(path_only.graph.stats.edges, 4);
    assert_eq!(path_only.graph.transition_count(), 3);

    let empty = World::new(
        config_version(),
        &format!("{}{REACHES_TWO}", crate::graph_world::CONFIG_CONTRACT),
        &[],
    );
    let mut request = empty.request(AB, vec![empty.item("ReachesTwo")], no_samples());
    request.deadlock_freedom = true;
    let mut result = run(request, &mut graph_output_owner);
    for instance in &result.items[0] {
        crate::state_graph::assert_outcome_fields(
            &(instance.outcome),
            &(StateGraphOutcome::NoInitialState),
            &mut graph_output_owner,
        );
    }
    assert!(matches!(
        result.deadlock,
        Some(ModelCheckOutcome::Undecided {
            cause: fsl_replay::UndecidedCause::NoInitialState,
            ..
        })
    ));

    let unbounded = Model {
        package: "test/open",
        alias: "O",
        object: "Counter",
        population: "counters",
        symmetric: false,
        fields: vec![Field {
            name: "value",
            range: None,
        }],
        operations: vec![Operation {
            name: "set",
            modifies: &["value"],
        }],
    };
    let world = World::new(
        unbounded,
        "possible Big using v over (c: O::Counter) { c.value = 7 }\n",
        &[&[("c", &[("value", 0)])]],
    );
    let refusal = check_state_graph(
        world.request(&["c"], vec![world.item("Big")], no_samples()),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("an unbounded root refuses");
    assert!(
        matches!(refusal, ModelCheckRefusal::RequiresBound(_)),
        "{refusal:?}"
    );
}

/// FR-167-AC-5: AC-1's §7.2 request, run twice, gives equal explored graphs,
/// labels and open sets.
#[trace("TC-592", "FR-167-AC-5")]
#[test]
fn the_explored_graph_is_a_function_of_the_request() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let game = game_world(false, false, CAN_STILL_WIN);
    let mut once = || {
        run(
            game.request(&["g"], vec![game.item("CanStillWin")], no_samples()),
            &mut graph_output_owner,
        )
    };
    let (first, second) = (once(), once());
    crate::state_graph::assert_graph_fields(
        &(first.graph),
        &(second.graph),
        &mut graph_output_owner,
    );
    assert!(first.graph.nodes.iter().all(|node| !node.labels.is_empty()));
}

#[test]
#[trace(
    "TC-3244",
    "TC-3245",
    "FR-126-AC-26",
    "FR-126-AC-33",
    "FR-126-AC-34",
    "FR-126-AC-35",
    "FR-621-AC-37"
)]
fn duplicate_graph_roots_count_each_input_and_keep_the_first_witness() {
    use fsl_replay_base::model_check::spill::Resident;

    let _guard = SPILL_TEST_LOCK.lock().expect("spill test lock");
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let world = config_world(
        "always possible ReachThree using v over (c: Config::ConfigVersion) { c.versionNumber = 3 }\n",
        &[(2, 2), (2, 2)],
    );
    let check = |ceiling, max_depth| {
        let mut output = crate::analyze_cli_support::output_admission_for_limits(&limits);
        let mut request = world.request(AB, vec![world.item("ReachThree")], no_samples());
        request.deadlock_freedom = true;
        request.spill_memory_ceiling_bytes = ceiling;
        request.max_depth = max_depth;
        if max_depth == Some(0) {
            // A repeated recipe still fits after the first fills the distinct budget.
            request.limits.limits.max_states = 1;
        }
        request.fingerprint = Some(FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"ac".repeat(32)).unwrap(),
        });
        check_state_graph(request, &mut crate::route::TestRoot::new().exec())
            .expect("the checked config graph admits duplicate declarations")
    };
    let minimum = Resident::minimum();
    let denied = check(Some(minimum - 1), None);
    assert!(!denied.exploration_started);
    assert_eq!(denied.graph.stats.generated_model_initial_states, 0);
    let Some(ModelCheckOutcome::StoppedShared { stop, .. }) = &denied.deadlock else {
        panic!("a stopped deadlock item: {:?}", denied.deadlock);
    };
    assert_eq!(
        stop.setting,
        Some(ModelCheckLimit::SpillMemoryBytes.setting())
    );
    assert_eq!(stop.bound, Some(minimum - 1));

    // Two initial occurrences plus one update per object at each of 3 × 3 states.
    const INPUTS: u64 = 2 + 2 * 3 * 3;
    for ceiling in [None, Some(minimum)] {
        let roots = check(ceiling, Some(0));
        assert_eq!(roots.graph.stats.generated_model_initial_states, 2);
        assert_eq!(roots.graph.stats.nodes, 1);
        assert_eq!(roots.graph.stats.edges, 0);
        assert_eq!(roots.fingerprint_key_inputs, Some(2));
        let run = check(ceiling, None);
        assert_eq!(run.graph.stats.nodes, 9);
        assert_eq!(run.graph.stats.edges, 18);
        assert_eq!(run.graph.initial().len(), 2);
        assert!(run.graph.initial().iter().all(|root| root.index() == 0));
        assert_eq!(
            run.graph
                .nodes
                .iter()
                .filter(|node| node.depth == 0)
                .count(),
            1
        );
        assert_eq!(run.items[0].len(), AB.len());
        for instance in &run.items[0] {
            let StateGraphOutcome::Trapped { stem } = &instance.outcome else {
                panic!("neither counter can reach three");
            };
            assert_eq!(stem.initial, 0);
            assert!(stem.steps.is_empty());
        }
        assert_eq!(run.fingerprint_key_inputs, Some(INPUTS));
        assert!(matches!(
            run.deadlock,
            Some(ModelCheckOutcome::FingerprintComplete {
                fingerprint_key_inputs: INPUTS,
                ..
            })
        ));
    }
}

/// FR-126-AC-34 (TC-3245): spilling frontier and seen identities preserves
/// discovery order, graph outcomes and certificates in exact and fingerprint
/// modes.
#[trace("TC-3245", "FR-126-AC-34")]
#[test]
fn spilling_frontier_and_seen_set_preserves_state_graph_results() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let _guard = SPILL_TEST_LOCK.lock().expect("spill test lock");
    let counter = counter_kernel_world("", "");
    let seed = FingerprintSeed::from_hex(&"ac".repeat(32)).expect("valid seed");
    let run = |spill_memory_ceiling_bytes,
               fingerprint,
               output_owner: &mut fsl_foundation::budget::OutputAdmission| {
        let mut request = counter.request(&["c"], Vec::new(), no_samples());
        request.deadlock_freedom = true;
        request.spill_memory_ceiling_bytes = spill_memory_ceiling_bytes;
        request.fingerprint = fingerprint;
        check_state_graph(request, &mut crate::route::TestRoot::new().exec())
            .expect("the state graph is explored")
    };
    let exact_memory = run(None, None, &mut graph_output_owner);
    let exact_spill = run(Some(1024), None, &mut graph_output_owner);
    crate::state_graph::assert_graph_fields(
        &(exact_spill.graph),
        &(exact_memory.graph),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_item_fields(
        &(exact_spill.items),
        &(exact_memory.items),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_deadlock_fields(
        &(exact_spill.deadlock),
        &(exact_memory.deadlock),
        &mut graph_output_owner,
    );

    let fingerprint = Some(FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed,
    });
    let fingerprint_memory = run(None, fingerprint, &mut graph_output_owner);
    let fingerprint_spill = run(Some(1024), fingerprint, &mut graph_output_owner);
    assert!(
        fingerprint_memory
            .graph
            .nodes
            .iter()
            .all(|node| node.key.is_none()
                && node.identity.as_ref().is_some_and(|key| key.len() == 8))
    );
    assert!(
        fingerprint_spill
            .graph
            .nodes
            .iter()
            .all(|node| node.key.is_none()
                && node.identity.as_ref().is_some_and(|key| key.len() == 8))
    );
    crate::state_graph::assert_graph_fields(
        &(fingerprint_spill.graph),
        &(fingerprint_memory.graph),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_item_fields(
        &(fingerprint_spill.items),
        &(fingerprint_memory.items),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_deadlock_fields(
        &(fingerprint_spill.deadlock),
        &(fingerprint_memory.deadlock),
        &mut graph_output_owner,
    );

    let too_small = run(Some(1), None, &mut graph_output_owner);
    crate::state_graph::assert_end_fields(
        &(too_small.graph.end),
        &(stopped_at(ModelCheckLimit::SpillMemoryBytes, 1)),
        &mut graph_output_owner,
    );
    assert!(matches!(
        too_small.deadlock,
        Some(ModelCheckOutcome::StoppedShared { stop, .. })
            if stop.setting == Some(ModelCheckLimit::SpillMemoryBytes.setting())
                && stop.bound == Some(1)
    ));
}

/// FR-126-AC-34 (TC-3245): a run without a spill ceiling creates no scratch;
/// a spilling run removes its private scratch before returning.
#[trace("TC-3245", "FR-126-AC-34", "NFR-139-AC-3")]
#[test]
fn state_graph_spill_scratch_is_lazy_and_cleaned_up() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    const CHILD: &str = "QSL3542_SPILL_SCRATCH_CHILD";
    const TEST: &str = "state_graph::state_graph_spill_scratch_is_lazy_and_cleaned_up";
    const FINISHED: &str = "QSL3542_SPILL_LAZY_AND_CLEANUP_CHECKED";
    if let Some(directory) = std::env::var_os(CHILD) {
        assert_eq!(std::env::temp_dir(), PathBuf::from(directory));
    } else {
        let directory = tempfile::tempdir().expect("a private scratch-observation directory");
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", TEST, "--nocapture", "--test-threads=4"])
            .env(CHILD, directory.path())
            .env("TMPDIR", directory.path())
            .env("TMP", directory.path())
            .env("TEMP", directory.path())
            .output()
            .expect("the isolated scratch lifecycle test runs");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success(),
            "isolated scratch lifecycle test failed: {}\n{stdout}\n{stderr}",
            output.status
        );
        assert!(
            stdout.lines().any(|line| line == FINISHED),
            "the isolated test did not complete both lifecycle checks: {stdout}"
        );
        return;
    }
    let _guard = SPILL_TEST_LOCK.lock().expect("spill test lock");
    let scratch_paths = || -> BTreeSet<PathBuf> {
        let prefix = "fsl-model-check-";
        std::fs::read_dir(std::env::temp_dir())
            .expect("read temp directory")
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .filter(|path| {
                path.file_name()
                    .and_then(|name| name.to_str())
                    .is_some_and(|name| name.starts_with(prefix))
            })
            .collect()
    };
    let counter = counter_kernel_world("", "");
    let mut run = |spill_memory_ceiling_bytes| {
        let mut request = counter.request(&["c"], Vec::new(), no_samples());
        request.deadlock_freedom = true;
        request.spill_memory_ceiling_bytes = spill_memory_ceiling_bytes;
        check_state_graph(request, &mut crate::route::TestRoot::new().exec())
            .expect("the state graph is explored")
    };

    let before = scratch_paths();
    let _ = run(None);
    assert_eq!(
        scratch_paths(),
        before,
        "an unbounded run creates no scratch"
    );

    let before_spill = scratch_paths();
    let _ = run(Some(1024));
    assert_eq!(
        scratch_paths(),
        before_spill,
        "spilled segments are removed before the result returns"
    );
    println!("\n{FINISHED}");
}

/// FR-126-AC-35 (TC-3245): each supported storage operation failure refuses
/// the run with its store, operation and stable error category.
#[trace("TC-3245", "FR-126-AC-35")]
#[test]
fn spill_storage_operation_failures_are_typed_refusals() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let _guard = SPILL_TEST_LOCK.lock().expect("spill test lock");
    let counter = counter_kernel_world("", "");
    for (store, operation) in [
        ("frontier", "create"),
        ("seen-set", "create"),
        ("frontier", "read"),
        ("seen-set", "read"),
        ("frontier", "write"),
        ("seen-set", "write"),
        ("frontier", "flush"),
        ("seen-set", "flush"),
        ("frontier", "verify"),
        ("seen-set", "verify"),
        ("frontier", "close"),
        ("seen-set", "close"),
        ("frontier", "remove"),
    ] {
        inject_spill_failure_once(store, operation);
        let mut request = counter.request(&["c"], Vec::new(), no_samples());
        request.deadlock_freedom = true;
        request.spill_memory_ceiling_bytes = Some(1024);
        let refusal = check_state_graph(request, &mut crate::route::TestRoot::new().exec())
            .expect_err("an injected scratch failure refuses the check");
        let ModelCheckRefusal::SpillStorage(error) = refusal else {
            panic!("typed spill storage refusal: {refusal:?}");
        };
        assert_eq!(error.store, store, "{operation}");
        assert_eq!(error.operation, operation, "{store}");
        assert_eq!(error.category, "other", "{store} {operation}");
    }
}

// ---------------------------------------------------------------- FR-166

/// FR-166-AC-1: with the default limits and no seed, each `ReachesTwo`
/// instance gets a sampled witness from `(0, 0)` whose last state is the first
/// visited state where its bound config's `versionNumber` is 2, with seed 0
/// and a trace index below 64; phase 1 adds no explored witness.
#[trace("TC-591", "FR-166-AC-1")]
#[test]
fn default_phase_zero_samples_a_witness_for_each_instance() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(
            AB,
            vec![world.item("ReachesTwo")],
            ModelCheckLimits::default(),
        ),
        &mut graph_output_owner,
    );
    assert_eq!(result.seed, DEFAULT_WITNESS_SEED);
    assert_eq!(result.items[0].len(), 2, "one instance per universe key");
    for (instance, key) in result.items[0].iter().zip(["a", "b"]) {
        assert_eq!(instance.over, Some(world.reference(key)));
        let [witness] = witnesses(&instance.outcome) else {
            panic!("one witness per initial state");
        };
        let WitnessSource::Sampled(provenance) = &witness.source else {
            panic!("sampled: {:?}", witness.source);
        };
        assert_eq!(provenance.seed, 0);
        assert!(provenance.trace < DEFAULT_WITNESS_SAMPLES);
        assert_eq!(instance.sampled.len(), 1);
        assert_eq!(instance.sampled[0].as_ref(), Some(witness));
        let bound: Vec<i64> = positions(&world, AB, &witness.path)
            .iter()
            .map(|state| world.value(state, key, "versionNumber"))
            .collect();
        assert_eq!(bound.last(), Some(&2), "{key}: {bound:?}");
        assert!(!bound[..bound.len() - 1].contains(&2), "{key}: {bound:?}");
    }
}

/// FR-166-AC-2: `witness_samples` 0 draws no walk, so every witness is
/// phase 1's; `ReachesThree` under the default `witness_samples` draws its 64
/// walks per instance, finds none, and phase 1 decides it. With
/// [`SHORT_WALK`], 58 walks reach the step ceiling and six close early.
#[trace("TC-591", "FR-166-AC-2")]
#[test]
fn phase_zero_off_and_a_target_no_walk_reaches() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(&format!("{REACHES_TWO}{REACHES_THREE}"), &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    for instance in &result.items[0] {
        assert!(instance.sampled.is_empty());
        assert_eq!(instance.walks_stopped, 0);
        for witness in witnesses(&instance.outcome) {
            assert_eq!(witness.source, WitnessSource::Explored);
        }
    }
    let mut result = run(
        world.request(AB, vec![world.item("ReachesThree")], short_walks()),
        &mut graph_output_owner,
    );
    for instance in &result.items[0] {
        assert_eq!(instance.sampled, vec![None]);
        assert_eq!(instance.walks_stopped, 58);
        assert!(matches!(
            instance.outcome,
            StateGraphOutcome::Trapped { .. }
        ));
    }
}

/// FR-166-AC-2: the default phase-zero walks close on the 9-state/18-edge
/// cyclic subject before `max_walk_steps`, then phase 1 still proves the trap.
#[trace("FR-166-AC-2", "FR-166-AC-7")]
#[test]
fn default_phase_zero_closes_cyclic_walks_without_budget_stops() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_THREE, &[(0, 0)]);
    let mut result = run(
        world.request(
            AB,
            vec![world.item("ReachesThree")],
            ModelCheckLimits::default(),
        ),
        &mut graph_output_owner,
    );
    for instance in &result.items[0] {
        assert_eq!(instance.sampled, vec![None]);
        assert_eq!(instance.walks_stopped, 0);
        assert!(matches!(
            instance.outcome,
            StateGraphOutcome::Trapped { .. }
        ));
    }
    assert_eq!(
        (result.graph.stats.nodes, result.graph.stats.edges),
        (9, 18)
    );
}

/// FR-166-AC-3: over two snapshots `(0, 0)` and `(1, 1)` the witness for
/// initial state 1 has a trace index in `64..128`; seed 7 is recorded; two
/// requests with no seed give equal witnesses and record the default seed.
#[trace("TC-591", "FR-166-AC-3")]
#[test]
fn trace_indices_and_seeds_name_each_walk() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0), (1, 1)]);
    let request = |seed, output_owner: &mut fsl_foundation::budget::OutputAdmission| {
        let mut request = world.request(
            AB,
            vec![world.item("ReachesTwo")],
            ModelCheckLimits::default(),
        );
        request.seed = seed;
        run(request, output_owner)
    };
    let unseeded = request(None, &mut graph_output_owner);
    assert_eq!(unseeded.seed, DEFAULT_WITNESS_SEED);
    for instance in &unseeded.items[0] {
        let paths = witnesses(&instance.outcome);
        assert_eq!(paths.len(), 2);
        assert_eq!(paths[1].path.initial, 1);
        let WitnessSource::Sampled(provenance) = &paths[1].source else {
            panic!("sampled: {:?}", paths[1].source);
        };
        assert!(
            (64..128).contains(&provenance.trace),
            "{}",
            provenance.trace
        );
    }
    let repeated_unseeded = request(None, &mut graph_output_owner);
    crate::state_graph::assert_item_fields(
        &(unseeded.items),
        &(repeated_unseeded.items),
        &mut graph_output_owner,
    );
    let seeded = request(Some(7), &mut graph_output_owner);
    assert_eq!(seeded.seed, 7);
    for instance in &seeded.items[0] {
        for witness in witnesses(&instance.outcome) {
            let WitnessSource::Sampled(provenance) = &witness.source else {
                panic!("sampled: {:?}", witness.source);
            };
            assert_eq!(provenance.seed, 7);
        }
    }
}

/// FR-166-AC-4: `witness_samples` `u64::MAX` over two snapshots overflows
/// the trace index and stops the run before any walk, naming the limit and
/// its value; a cancelled handle stops it before the first walk.
#[trace("TC-591", "FR-166-AC-4")]
#[test]
fn an_overflowing_trace_index_and_a_cancellation_stop_before_any_walk() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0), (1, 1)]);
    let limits = ModelCheckLimits {
        witness_samples: u64::MAX,
        ..ModelCheckLimits::default()
    };
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], limits),
        &mut graph_output_owner,
    );
    let end = stopped_at(ModelCheckLimit::WitnessSamples, u64::MAX);
    crate::state_graph::assert_end_fields(&(result.graph.end), &(end), &mut graph_output_owner);
    assert!(result.graph.nodes.is_empty());
    assert_eq!(
        ModelCheckLimit::WitnessSamples.setting(),
        "model_check.witness_samples"
    );
    for instance in &result.items[0] {
        {
            let StateGraphOutcome::NoDecision {
                end: native_end,
                open: native_open,
            } = &(instance.outcome)
            else {
                panic!("the original outcome must remain undecided");
            };
            crate::state_graph::assert_end_fields(native_end, &end, &mut graph_output_owner);
            assert_eq!(native_open, &(BTreeSet::new()));
        };
    }

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel);
    let result = check_state_graph(
        world.request(
            AB,
            vec![world.item("ReachesTwo")],
            ModelCheckLimits::default(),
        ),
        &mut fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage()),
    )
    .expect("checked");
    let cancelled = RunEnd::Stopped(fsl_foundation::stop_record::StopRecord::interruption(
        CancelCause::Requested,
    ));
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(cancelled),
        &mut graph_output_owner,
    );
    assert!(result.graph.nodes.is_empty());
    for instance in &result.items[0] {
        assert!(instance.sampled.is_empty());
    }
}

/// TC-613 (FR-166-AC-5's engine half; its settlement is FR-169's): the
/// `Divides` target holds at `(1, 0)` and has no value at `(2, 0)`. Phase 0
/// finds a witness ending at `va = 1`, and exploration still runs to
/// completion and returns `Undefined` at `(2, 0)`; `ReachesTwo` under the
/// same limits is `Witnessed` only after exploration completes with no open
/// node.
#[trace("TC-613", "FR-168-AC-7")]
#[test]
fn a_sampled_witness_never_hides_an_undefined_target() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_kernel_world(&format!("{REACHES_TWO}{DIVIDES}"), &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("Divides")], ModelCheckLimits::default()),
        &mut graph_output_owner,
    );
    let instance = &result.items[0][0];
    let [Some(sampled)] = instance.sampled.as_slice() else {
        panic!("a sampled witness: {:?}", instance.sampled);
    };
    assert!(matches!(sampled.source, WitnessSource::Sampled(_)));
    assert_eq!(versions(&world, &sampled.path).last().map(|v| v.0), Some(1));
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(RunEnd::Completed),
        &mut graph_output_owner,
    );
    assert_eq!(result.graph.nodes.len(), 9);
    let StateGraphOutcome::Undefined { stem, undefined } = &instance.outcome else {
        panic!("undefined: {:?}", instance.outcome);
    };
    assert_eq!(versions(&world, stem), vec![(0, 0), (1, 0), (2, 0)]);
    assert_eq!(undefined.predicate, Some(PredicateRole::Target));
    assert_eq!(
        undefined.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );

    let mut result = run(
        world.request(
            AB,
            vec![world.item("ReachesTwo")],
            ModelCheckLimits::default(),
        ),
        &mut graph_output_owner,
    );
    assert!(result.graph.open.is_empty());
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(RunEnd::Completed),
        &mut graph_output_owner,
    );
    for instance in &result.items[0] {
        let StateGraphOutcome::Witnessed { paths, .. } = &instance.outcome else {
            panic!("witnessed: {:?}", instance.outcome);
        };
        assert!(matches!(paths[0].source, WitnessSource::Sampled(_)));
    }
}

/// TC-614 (FR-166-AC-6's engine half; its settlement is FR-169's):
/// `ReachesTwo` with the default `witness_samples` and `max_states` 2 gets a
/// sampled witness per instance, the exploration stops at `max_states`, and
/// the outcome is `WitnessedUnchecked` with `Sampled` sources; with
/// `witness_samples` 0 the same run decides nothing.
#[trace("TC-614", "FR-166-AC-6", "FR-168-AC-8")]
#[test]
fn a_stopped_exploration_leaves_sampled_witnesses_unchecked() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let end = stopped_at(ModelCheckLimit::MaxStates, 2);
    let mut result = run(
        world.request(
            AB,
            vec![world.item("ReachesTwo")],
            max_states(ModelCheckLimits::default(), 2),
        ),
        &mut graph_output_owner,
    );
    for instance in &result.items[0] {
        let StateGraphOutcome::WitnessedUnchecked {
            paths,
            end: ended,
            open,
        } = &instance.outcome
        else {
            panic!("unchecked: {:?}", instance.outcome);
        };
        crate::state_graph::assert_end_fields(&(*ended), &(end), &mut graph_output_owner);
        assert_eq!(*open, BTreeSet::from([OpenCause::NotExpanded]));
        assert!(matches!(paths[0].source, WitnessSource::Sampled(_)));
    }
    let mut result = run(
        world.request(
            AB,
            vec![world.item("ReachesTwo")],
            max_states(no_samples(), 2),
        ),
        &mut graph_output_owner,
    );
    for instance in &result.items[0] {
        {
            let StateGraphOutcome::NoDecision {
                end: native_end,
                open: native_open,
            } = &(instance.outcome)
            else {
                panic!("the original outcome must remain undecided");
            };
            crate::state_graph::assert_end_fields(native_end, &end, &mut graph_output_owner);
            assert_eq!(native_open, &(BTreeSet::from([OpenCause::NotExpanded])));
        };
    }
}

/// A `max_states` below the subject's distinct initial states stops the run
/// before sampling, inserting a node, or deciding `ReachesTwo`.
#[trace("TC-521", "FR-126-AC-26")]
#[test]
fn a_state_limit_below_the_initial_states_decides_nothing() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0), (1, 1), (2, 2)]);
    let end = stopped_at(ModelCheckLimit::MaxStates, 1);
    let mut result = run(
        world.request(
            AB,
            vec![world.item("ReachesTwo")],
            max_states(ModelCheckLimits::default(), 1),
        ),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_end_fields(&(result.graph.end), &(end), &mut graph_output_owner);
    assert_eq!(result.graph.stats.generated_model_initial_states, 1);
    assert!(result.graph.nodes.is_empty());
    for instance in &result.items[0] {
        assert!(instance.sampled.is_empty());
        assert_eq!(instance.walks_stopped, 0);
        {
            let StateGraphOutcome::NoDecision {
                end: native_end,
                open: native_open,
            } = &(instance.outcome)
            else {
                panic!("the original outcome must remain undecided");
            };
            crate::state_graph::assert_end_fields(native_end, &end, &mut graph_output_owner);
            assert_eq!(native_open, &(BTreeSet::new()));
        };
    }
}

/// A nontrivial declared group checks closure only after bounded admission.
#[trace("TC-521", "FR-126-AC-26")]
#[test]
fn state_graph_symmetry_closure_respects_max_states_before_sampling() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let keys = &["a", "b", "c"];
    let world = crate::graph_world::symmetric_config_world_over(
        "",
        REACHES_TWO,
        keys,
        &[vec![0, 0, 0], vec![0, 1, 1], vec![0, 2, 2], vec![1, 2, 2]],
    );
    let mut request = world.request(
        keys,
        vec![world.item("ReachesTwo")],
        max_states(ModelCheckLimits::default(), 1),
    );
    request.deadlock_freedom = true;
    request
        .reductions
        .symmetry
        .push(fsl_route::reductions::SymmetryDeclaration {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            classes: vec![vec!["b".to_owned(), "c".to_owned()]],
        });
    let mut result = run(request, &mut graph_output_owner);
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(stopped_at(ModelCheckLimit::MaxStates, 1)),
        &mut graph_output_owner,
    );
    assert_eq!(result.graph.stats.generated_model_initial_states, 1);
    let Some(ModelCheckOutcome::StoppedShared { stats, .. }) = &result.deadlock else {
        panic!("a stopped deadlock item: {:?}", result.deadlock);
    };
    assert_eq!(stats.generated_model_initial_states, 1);
    assert!(result.items[0]
        .iter()
        .all(|instance| instance.sampled.is_empty()));
}

/// Two distinct concrete initial recipes related by the selected swap close
/// the initial set; symmetry admission must not replace one recipe with the
/// other's canonical representative before closure checks it.
#[trace("TC-521", "FR-126-AC-26", "FR-151-AC-4")]
#[test]
fn state_graph_symmetry_closure_keeps_concrete_initial_roots() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let keys = &["a", "b", "c"];
    let world = crate::graph_world::symmetric_config_world_over(
        "",
        REACHES_TWO,
        keys,
        &[vec![0, 1, 2], vec![0, 2, 1]],
    );
    let mut request = world.request(keys, vec![world.item("ReachesTwo")], no_samples());
    request.max_depth = Some(0);
    request
        .reductions
        .symmetry
        .push(fsl_route::reductions::SymmetryDeclaration {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            classes: vec![vec!["b".to_owned(), "c".to_owned()]],
        });

    let mut result = run(request, &mut graph_output_owner);
    assert_eq!(
        result.graph.initial().len(),
        2,
        "the graph keeps both concrete initial roots"
    );
    assert_eq!(
        result.graph.stats.nodes, 2,
        "both admitted roots are explored"
    );
    assert!(matches!(
        result.items[0][0].outcome,
        StateGraphOutcome::NoDecision { .. }
    ));
}

/// Phase 0 and phase 1 reuse the same declaration-order initial states.
#[trace("TC-521", "FR-126-AC-26")]
#[test]
fn sampled_state_graph_generates_each_initial_state_once() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let starts = [(0, 0), (1, 1), (1, 2), (2, 2)];
    let world = config_world(REACHES_TWO, &starts);
    let limits = ModelCheckLimits {
        witness_samples: 1,
        ..ModelCheckLimits::default()
    };
    let mut request = world.request(AB, vec![world.item("ReachesTwo")], limits);
    request.max_depth = Some(0);
    let mut result = run(request, &mut graph_output_owner);
    assert_eq!(
        result.graph.stats.generated_model_initial_states,
        starts.len() as u64
    );
    assert_eq!(result.graph.initial().len(), starts.len());
    for instance in &result.items[0] {
        assert_eq!(instance.sampled.len(), starts.len());
        let witness = instance.sampled[3]
            .as_ref()
            .expect("the fourth start holds the target");
        assert_eq!(witness.path.initial, 3);
        let WitnessSource::Sampled(provenance) = &witness.source else {
            panic!("expected a sampled witness: {witness:?}");
        };
        assert_eq!(provenance.trace, 3);
    }
}

/// A walk that serves `ReachesTwo` and `ReachesThree` runs on after
/// `ReachesTwo` finds its target. The `ReachesThree` walks stop at the short
/// step ceiling or when their observed subgraph closes, yet each `ReachesTwo`
/// witness records `Reached`: it equals the witness of the walk the item
/// draws with no other item pending, which ends at its target.
#[test]
fn each_sampled_witness_records_that_its_walk_reached_the_target() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(&format!("{REACHES_TWO}{REACHES_THREE}"), &[(0, 0)]);
    let shared = run(
        world.request(
            AB,
            vec![world.item("ReachesTwo"), world.item("ReachesThree")],
            short_walks(),
        ),
        &mut graph_output_owner,
    );
    for instance in &shared.items[1] {
        assert_eq!(instance.walks_stopped, 58, "the premise");
    }
    let alone = run(
        world.request(AB, vec![world.item("ReachesTwo")], short_walks()),
        &mut graph_output_owner,
    );
    for (instance, single) in shared.items[0].iter().zip(&alone.items[0]) {
        let [Some(witness)] = instance.sampled.as_slice() else {
            panic!("a sampled witness: {:?}", instance.sampled);
        };
        let WitnessSource::Sampled(provenance) = &witness.source else {
            panic!("sampled: {:?}", witness.source);
        };
        assert_eq!(provenance.stopped, StopReason::Reached);
        assert_eq!(instance.sampled, single.sampled);
    }
}

/// TC-618 (FR-166-AC-7's engine half; the terminal record is FR-169's):
/// `ReachesThree` under the default `witness_samples` draws 64 walks per
/// instance; with [`SHORT_WALK`] steps, exactly 58 hit `max_walk_steps` and
/// six stop at closure. With `max_walk_steps` 1
/// `ReachesTwo` gets no sampled witness, its target two steps away; with
/// horizon 1 no walk is counted as stopped by the budget, and every walk
/// takes at most 1 step: `ReachesTwo` gets no sampled witness under it,
/// and under horizon 2 a witness of 2 steps.
#[trace("TC-618")]
#[test]
fn the_walk_budget_bounds_and_counts_each_walk() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(&format!("{REACHES_TWO}{REACHES_THREE}"), &[(0, 0)]);
    let defaults = ModelCheckLimits::default();
    assert_eq!(defaults.max_walk_steps, DEFAULT_MAX_WALK_STEPS);
    assert_eq!(DEFAULT_MAX_WALK_STEPS, 4_096);
    assert_eq!(
        ModelCheckLimit::MaxWalkSteps.setting(),
        "model_check.max_walk_steps"
    );
    let mut result = run(
        world.request(AB, vec![world.item("ReachesThree")], short_walks()),
        &mut graph_output_owner,
    );
    for instance in &result.items[0] {
        assert_eq!(instance.walks_stopped, 58);
    }

    let short = ModelCheckLimits {
        max_walk_steps: 1,
        ..defaults
    };
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], short),
        &mut graph_output_owner,
    );
    for instance in &result.items[0] {
        assert_eq!(instance.sampled, vec![None]);
        assert_eq!(instance.walks_stopped, 64);
        for witness in witnesses(&instance.outcome) {
            assert_eq!(witness.source, WitnessSource::Explored);
        }
    }

    let mut horizon = |depth| {
        let mut request = world.request(
            AB,
            vec![world.item("ReachesThree"), world.item("ReachesTwo")],
            defaults,
        );
        request.max_depth = Some(depth);
        run(request, &mut graph_output_owner)
    };
    let result = horizon(1);
    for instance in &result.items[0] {
        assert_eq!(instance.walks_stopped, 0);
    }
    for instance in &result.items[1] {
        assert_eq!(instance.sampled, vec![None]);
    }
    let result = horizon(2);
    for instance in &result.items[1] {
        let [Some(witness)] = instance.sampled.as_slice() else {
            panic!("a sampled witness: {:?}", instance.sampled);
        };
        assert_eq!(witness.path.steps.len(), 2);
    }
}

/// FR-168-AC-15 (TC-593): an impossible target is trapped at the initial
/// state under either symmetry or partial-order reduction.
#[trace("TC-593", "FR-168-AC-15")]
#[test]
fn an_impossible_target_is_trapped_under_each_reduction() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = crate::graph_world::symmetric_config_world_over(
        "",
        "possible Impossible using v over (c: Config::ConfigVersion) { c.versionNumber = 0 and c.versionNumber = 1 }\n",
        &["a", "b", "c"],
        &[vec![0, 0, 0]],
    );
    let mut symmetry = world.request(
        &["a", "b", "c"],
        vec![world.item("Impossible")],
        no_samples(),
    );
    symmetry
        .reductions
        .symmetry
        .push(fsl_route::reductions::SymmetryDeclaration {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            classes: vec![vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]],
        });
    let mut result = run(symmetry, &mut graph_output_owner);
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(RunEnd::Completed),
        &mut graph_output_owner,
    );
    let instance = &result.items[0][0];
    let StateGraphOutcome::Trapped { stem } = &instance.outcome else {
        panic!(
            "the symmetric impossible target is trapped: {:?}",
            instance.outcome
        );
    };
    assert_eq!(stem.initial, 0);
    assert!(stem.steps.is_empty());
    let bound = ModelInstance {
        population: filament_checked::key::DeclarationKey {
            package: "test/config".to_owned(),
            node: "ix://test/config/config_history".to_owned(),
        },
        key: "a".to_owned(),
    };
    let replay = world
        .replay_evidence(
            world.claim("Impossible"),
            fsl_replay::GraphEvidence::Trap {
                stem: copy_path(stem),
                closure: fsl_replay::TrapClosure::StateGraph,
                over: vec![bound],
            },
            &["a", "b", "c"],
            Default::default(),
        )
        .expect("the trap replays over the concrete closure");
    assert!(matches!(
        &(replay.settlement),
        fsl_replay::GraphReplaySettlement::Reproduced
    ));

    let job = job_world_with_claims(
        false,
        false,
        "possible Impossible using v over (j: M::Job) { j.a = 0 and j.a = 1 }\n",
    );
    let mut por = job.request(&["j"], vec![job.item("Impossible")], no_samples());
    por.reductions.partial_order = true;
    let mut result = run(por, &mut graph_output_owner);
    crate::state_graph::assert_end_fields(
        &(result.graph.end),
        &(RunEnd::Completed),
        &mut graph_output_owner,
    );
    let instance = &result.items[0][0];
    let StateGraphOutcome::Trapped { stem } = &instance.outcome else {
        panic!(
            "the POR impossible target is trapped: {:?}",
            instance.outcome
        );
    };
    assert_eq!(stem.initial, 0);
    assert!(stem.steps.is_empty());
    let bound = ModelInstance {
        population: filament_checked::key::DeclarationKey {
            package: "test/job".to_owned(),
            node: "ix://test/job/jobs".to_owned(),
        },
        key: "j".to_owned(),
    };
    let replay = job
        .replay_evidence(
            job.claim("Impossible"),
            fsl_replay::GraphEvidence::Trap {
                stem: copy_path(stem),
                closure: fsl_replay::TrapClosure::StateGraph,
                over: vec![bound],
            },
            &["j"],
            Default::default(),
        )
        .expect("the POR trap replays over the concrete closure");
    assert!(matches!(
        &(replay.settlement),
        fsl_replay::GraphReplaySettlement::Reproduced
    ));
}

// ---------------------------------------------------------------- FR-168

/// FR-168-AC-1: with phase 0 off, `ReachesTwo` for `c = a` returns
/// `Witnessed` with `(0, 0) -upd(a)-> (1, 0) -upd(a)-> (2, 0)` and for
/// `c = b` the same with `upd(b)`; `ReachesThree` returns `Trapped` at
/// `(0, 0)` with an empty stem for each instance.
#[trace("TC-593", "FR-168-AC-1")]
#[test]
fn explored_witnesses_and_an_initial_trap() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(&format!("{REACHES_TWO}{REACHES_THREE}"), &[(0, 0)]);
    let mut result = run(
        world.request(
            AB,
            vec![world.item("ReachesTwo"), world.item("ReachesThree")],
            no_samples(),
        ),
        &mut graph_output_owner,
    );
    for (instance, key) in result.items[0].iter().zip(["a", "b"]) {
        let StateGraphOutcome::Witnessed { paths, .. } = &instance.outcome else {
            panic!("witnessed: {:?}", instance.outcome);
        };
        let expected = expected_steps(
            &world,
            AB,
            0,
            &[("attemptUpdate", key), ("attemptUpdate", key)],
        );
        assert_eq!(
            paths,
            &[GraphWitness {
                path: ModelPath {
                    initial: 0,
                    steps: expected
                },
                source: WitnessSource::Explored,
            }]
        );
    }
    assert_eq!(
        versions(&world, &witnesses(&result.items[0][0].outcome)[0].path),
        vec![(0, 0), (1, 0), (2, 0)]
    );
    for instance in &result.items[1] {
        crate::state_graph::assert_outcome_fields(
            &(instance.outcome),
            &(StateGraphOutcome::Trapped {
                stem: ModelPath {
                    initial: 0,
                    steps: Vec::new(),
                },
            }),
            &mut graph_output_owner,
        );
    }
}

/// FR-168-AC-2: §7.2's `CanStillWin` is `Trapped` at `Lost` with stem
/// `play, lose`; with `from (x.phase != Lost)` it `Holds`; with `restart`
/// and no `from` it `Holds`. AC-6: each, run twice, gives equal outcomes.
#[trace("TC-593", "FR-168-AC-2", "FR-168-AC-6")]
#[test]
fn always_possible_traps_and_holds() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let mut decide = |restart: bool, body: &str, name: &str| {
        let world = game_world(false, restart, body);
        let mut once = || {
            run(
                world.request(&["g"], vec![world.item(name)], no_samples()),
                &mut graph_output_owner,
            )
        };
        let (mut first, second) = (once(), once());
        crate::state_graph::assert_item_fields(
            &(first.items),
            &(second.items),
            &mut graph_output_owner,
        );
        (world, first.items[0].remove(0).outcome)
    };
    let (world, outcome) = decide(false, CAN_STILL_WIN, "CanStillWin");
    let StateGraphOutcome::Trapped { stem } = &outcome else {
        panic!("trapped: {outcome:?}");
    };
    assert_eq!(names(&stem.steps), ["play", "lose"]);
    let last = positions(&world, &["g"], stem).pop().expect("a state");
    assert_eq!(world.value(&last, "g", "phase"), 2);

    let guarded = "always possible Guarded using v over (x: G::Game) from (x.phase != 2) \
                   { x.phase = 3 }\n";
    assert!(matches!(
        decide(false, guarded, "Guarded").1,
        StateGraphOutcome::Holds { .. }
    ));
    assert!(matches!(
        decide(true, CAN_STILL_WIN, "CanStillWin").1,
        StateGraphOutcome::Holds { .. }
    ));
}

/// FR-126-AC-32/33 (TC-3244): fingerprint state-graph nodes retain only the
/// fixed-width identity, while a found trap reconstructs the exact canonical
/// path and returns the same outcome as exact mode.
#[trace("TC-3244", "FR-126-AC-32", "FR-126-AC-33")]
#[test]
fn fingerprint_state_graph_replays_found_trap_with_exact_path() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = game_world(false, false, CAN_STILL_WIN);
    let exact = run(
        world.request(&["g"], vec![world.item("CanStillWin")], no_samples()),
        &mut graph_output_owner,
    );
    let mut request = world.request(&["g"], vec![world.item("CanStillWin")], no_samples());
    request.fingerprint = Some(FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed: FingerprintSeed::from_hex(&"ac".repeat(32)).expect("valid seed"),
    });
    let fingerprint = run(request, &mut graph_output_owner);

    assert!(matches!(
        exact.items[0][0].outcome,
        StateGraphOutcome::Trapped { .. }
    ));
    crate::state_graph::assert_outcome_fields(
        &(fingerprint.items[0][0].outcome),
        &(exact.items[0][0].outcome),
        &mut graph_output_owner,
    );
    let StateGraphOutcome::Trapped { stem } = &fingerprint.items[0][0].outcome else {
        panic!("fingerprint mode reconstructs the trap path");
    };
    assert_eq!(names(&stem.steps), ["play", "lose"]);
    assert!(
        fingerprint
            .graph
            .nodes
            .iter()
            .all(|node| node.key.is_none()
                && node.identity.as_ref().is_some_and(|key| key.len() == 8))
    );
}

/// FR-168-AC-3: §7.3's `InOneWay` returns `PathPair` with an empty stem,
/// first `stepA, stepB, finish` and second `stepB, stepA, finish`; the
/// sequenced job `Holds`; the sequenced job with `reset` returns `PathPair`
/// with second `stepA, reset, stepA, stepB, finish`.
#[trace("TC-593", "FR-168-AC-3")]
#[test]
fn unique_path_counts_paths() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let mut decide = |sequenced, reset| {
        let world = job_world(sequenced, reset);
        let mut result = run(
            world.request(&["j"], vec![world.item("InOneWay")], no_samples()),
            &mut graph_output_owner,
        );
        result.items[0].remove(0).outcome
    };
    let StateGraphOutcome::PathPair {
        stem,
        first,
        second,
    } = decide(false, false)
    else {
        panic!("a path pair");
    };
    assert!(stem.steps.is_empty());
    assert_eq!(names(&first), ["stepA", "stepB", "finish"]);
    assert_eq!(names(&second), ["stepB", "stepA", "finish"]);
    assert!(matches!(
        decide(true, false),
        StateGraphOutcome::Holds { .. }
    ));
    let StateGraphOutcome::PathPair {
        stem,
        first,
        second,
    } = decide(true, true)
    else {
        panic!("a path pair");
    };
    assert!(stem.steps.is_empty());
    assert_eq!(names(&first), ["stepA", "stepB", "finish"]);
    assert_eq!(
        names(&second),
        ["stepA", "reset", "stepA", "stepB", "finish"]
    );
}

/// The path pair `unique path Once from (x.pos = 0) to (x.pos = <to>)`
/// returns over `world`'s object `f`, with `f`'s state after the second
/// path, after checking the premise that canonical order out of `pos = 0`
/// is `order`.
fn second_path_choice(world: &World, to: i64, order: [&str; 2]) -> (Vec<String>, Vec<String>) {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let mut result = run(
        world.request(&["f"], vec![world.item("Once")], no_samples()),
        &mut graph_output_owner,
    );
    let root = node_of(
        &result,
        state_key_where(world, &["f"], |state| world.value(state, "f", "pos") == 0),
    );
    assert_eq!(edge_names(&result, root), order, "the premise");
    let StateGraphOutcome::PathPair {
        stem,
        first,
        second,
    } = &result.items[0][0].outcome
    else {
        panic!("a path pair: {:?}", result.items[0][0].outcome);
    };
    assert!(stem.steps.is_empty());
    for path in [first, second] {
        let last = positions(
            world,
            &["f"],
            &ModelPath {
                initial: 0,
                steps: copy_steps(path),
            },
        )
        .pop()
        .expect("a state");
        assert_eq!(world.value(&last, "f", "pos"), to);
    }
    (names(first), names(second))
}

/// FR-168-AC-10, `Ladder`: the first path is `a, c`; the deviations `b, e`
/// (position 0) and `a, d` (position 1) are as short, and each takes an
/// edge ranked above the first path's, so the later one, `a, d`, is the
/// lesser by canonical edge order.
#[trace("TC-593", "FR-168-AC-10")]
#[test]
fn an_equal_length_later_deviation_wins_over_an_earlier_one_ranked_above() {
    let world = ladder_world(
        "unique path Once using v over (x: L::Ladder) from (x.pos = 0) to (x.pos = 3);\n",
    );
    let (first, second) = second_path_choice(&world, 3, ["a", "b"]);
    assert_eq!(first, ["a", "c"]);
    assert_eq!(second, ["a", "d"]);
}

/// FR-168-AC-10, `Detour`: the first path is `t, w`; the deviations
/// `s, u, x` (position 0, by `s`, ranked below `t`) and `t, y, x`
/// (position 1) both take three steps, so the earlier one, `s, u, x`, is
/// the lesser by canonical edge order.
#[trace("TC-593", "FR-168-AC-10")]
#[test]
fn an_equal_length_earlier_deviation_ranked_below_wins() {
    let world = detour_world(
        "unique path Once using v over (x: D::Detour) from (x.pos = 0) to (x.pos = 5);\n",
    );
    let (first, second) = second_path_choice(&world, 5, ["s", "t"]);
    assert_eq!(first, ["t", "w"]);
    assert_eq!(second, ["s", "u", "x"]);
}

/// A `unique path` item under a horizon: §7.3's jobs under `max_depth` 1
/// leave the depth-1 nodes open, `MaxDepth`. The closed initial node counts
/// no path to `done` only because the nodes it reaches are open, so it is
/// no trap: the sequenced job, whose claim holds, and the unsequenced one
/// both decide nothing.
#[test]
fn a_unique_path_under_a_horizon_is_never_trapped_by_open_nodes() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    for sequenced in [true, false] {
        let world = job_world(sequenced, false);
        let mut request = world.request(&["j"], vec![world.item("InOneWay")], no_samples());
        request.max_depth = Some(1);
        let mut result = run(request, &mut graph_output_owner);
        let root = result.graph.initial()[0];
        assert!(!result.graph.open.contains_key(&root), "the premise");
        assert!(!result.graph.open.is_empty());
        crate::state_graph::assert_outcome_fields(
            &(result.items[0][0].outcome),
            &(StateGraphOutcome::NoDecision {
                end: RunEnd::Completed,
                open: BTreeSet::from([OpenCause::MaxDepth]),
            }),
            &mut graph_output_owner,
        );
    }
}

/// FR-168-AC-4: the game with `n` and `celebrate` under horizon 3: the trap
/// at `Lost` counts although the node `Won` with `n = 1` is open, and
/// `possible x.phase = Won and x.n = 50` decides nothing: `end` `Completed`,
/// open cause `MaxDepth`.
#[trace("TC-593", "FR-168-AC-4")]
#[test]
fn a_trap_counts_past_a_horizon_and_an_unreached_target_does_not() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let body = format!(
        "{CAN_STILL_WIN}possible Fifty using v over (x: G::Game) {{ x.phase = 3 and x.n = 50 }}\n"
    );
    let world = game_world(true, false, &body);
    let mut request = world.request(
        &["g"],
        vec![world.item("CanStillWin"), world.item("Fifty")],
        no_samples(),
    );
    request.max_depth = Some(3);
    let mut result = run(request, &mut graph_output_owner);
    let won_one = state_key_where(&world, &["g"], |state| {
        world.value(state, "g", "phase") == 3 && world.value(state, "g", "n") == 1
    });
    let open = node_of(&result, won_one);
    assert_eq!(result.graph.open.get(&open), Some(&OpenCause::MaxDepth));
    let StateGraphOutcome::Trapped { stem } = &result.items[0][0].outcome else {
        panic!("trapped: {:?}", result.items[0][0].outcome);
    };
    assert_eq!(names(&stem.steps), ["play", "lose"]);
    crate::state_graph::assert_outcome_fields(
        &(result.items[1][0].outcome),
        &(StateGraphOutcome::NoDecision {
            end: RunEnd::Completed,
            open: BTreeSet::from([OpenCause::MaxDepth]),
        }),
        &mut graph_output_owner,
    );
}

/// FR-168-AC-5: `Divides` for `c = a` returns `Undefined` with the canonical
/// path `(0, 0) -upd(a)-> (1, 0) -upd(a)-> (2, 0)`, `where` `(2, 0)` and
/// cause division by zero, although `(1, 0)` satisfies the target.
#[trace("TC-612", "FR-168-AC-5")]
#[test]
fn an_undefined_target_refutes_in_place_of_a_witness() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_kernel_world(DIVIDES, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("Divides")], no_samples()),
        &mut graph_output_owner,
    );
    let StateGraphOutcome::Undefined { stem, undefined } = &result.items[0][0].outcome else {
        panic!("undefined: {:?}", result.items[0][0].outcome);
    };
    assert_eq!(
        stem.steps,
        expected_steps(
            &world,
            AB,
            0,
            &[("attemptUpdate", "a"), ("attemptUpdate", "a")]
        )
    );
    assert_eq!(versions(&world, stem), vec![(0, 0), (1, 0), (2, 0)]);
    assert_eq!(undefined.state_key, stem.steps[1].post_state);
    assert_eq!(undefined.predicate, Some(PredicateRole::Target));
    assert!(undefined.locus.is_some());
    assert_eq!(
        undefined.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
}

/// The instance `c = key` of a claim over `world` with universe `keys`.
fn bound_to(world: &World, keys: &[&str], key: &str) -> ModelInstance {
    ModelInstance {
        population: world.subject(keys).simulation.universes[0]
            .population
            .clone(),
        key: key.to_owned(),
    }
}

/// Check and settle `claim`'s instance bound to `over` with phase 0 off,
/// replaying its undefined evidence through FR-170, with the deadlock-freedom
/// item beside it.
fn settle_undefined(
    world: &World,
    keys: &[&str],
    claim: &str,
    over: &ModelInstance,
    graph_output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> SettledStateGraphRun {
    let claim = world.claim(claim);
    let mut request = world.request(
        keys,
        vec![StateGraphItem::for_binding(claim, over.clone())],
        no_samples(),
    );
    request.deadlock_freedom = true;
    world
        .settle_requested_graph(request, graph_output_owner, &Cancel::new())
        .expect("the subject is checked")
}

/// FR-168-AC-11 (TC-612): the `Guard` precondition has no value at
/// `versionNumber = 2`. `ReachesTwo`, which has a witness there,
/// `CanReachTwo`, and `ReachesThree`, which no node satisfies, each return
/// that one `Undefined` evidence, not a witness or a trap, and settle
/// `refuted` after it replays; `va = 2` is open `UndecidedSuccessor`.
#[trace("TC-612", "FR-168-AC-11")]
#[test]
fn an_undefined_operation_guard_is_reported_at_its_contract_site() {
    let guard = "pre Guard using v on Config::ConfigVersion::attemptUpdate { \
        quotient(2 - self.versionNumber) >= 1 }\n";
    let claims = format!(
        "{REACHES_TWO}{REACHES_THREE}\
         always possible CanReachTwo using v over (c: Config::ConfigVersion) \
         {{ c.versionNumber = 2 }}\n"
    );
    let world = config_replayable_kernel_world(guard, &claims, &["a"], &[vec![0]]);
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);
    let over = bound_to(&world, &["a"], "a");
    let mut evidence = Vec::new();
    for claim in ["ReachesTwo", "CanReachTwo", "ReachesThree"] {
        let settled = settle_undefined(&world, &["a"], claim, &over, &mut graph_output_owner);
        let result = &settled.run;
        let StateGraphOutcome::Undefined { stem, undefined } = &result.items[0][0].outcome else {
            panic!("{claim}: {:?}", result.items[0][0].outcome);
        };
        assert_eq!(
            stem.steps,
            expected_steps(
                &world,
                &["a"],
                0,
                &[("attemptUpdate", "a"), ("attemptUpdate", "a")]
            ),
            "{claim}"
        );
        let versions: Vec<i64> = positions(&world, &["a"], stem)
            .iter()
            .map(|state| world.value(state, "a", "versionNumber"))
            .collect();
        assert_eq!(versions, vec![0, 1, 2], "{claim}");
        assert_eq!(undefined.state_key, stem.steps[1].post_state);
        assert_eq!(undefined.predicate, None);
        let route = crate::route::TestRoot::new();
        let exec = route.exec();
        assert_eq!(
            undefined.locus,
            system(&world, &["a"])
                .state_clause_locus("Guard", &exec)
                .expect("the state clause location is bounded")
        );
        assert!(undefined.locus.is_some());
        assert_eq!(undefined.transition, Some(stem.steps[1].transition.clone()));
        assert_eq!(
            undefined.cause,
            fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
        );
        let at = node_of(result, undefined.state_key.clone());
        assert_eq!(
            result.graph.open.get(&at),
            Some(&OpenCause::UndecidedSuccessor)
        );
        let record = &settled.records[0][0];
        assert!(matches!(
            record.value().native_value(),
            TerminalValue::Refuted
        ));
        assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
        assert_eq!(record.undefined(), Some(undefined));
        evidence.push((copy_path(stem), undefined.clone()));
    }
    assert_eq!(evidence[0], evidence[1]);
    assert_eq!(evidence[0], evidence[2]);
}

/// FR-168-AC-12 (TC-612): a terminal predicate has no value at `value = 3`,
/// even though that state satisfies the possible target.
#[trace("TC-612", "FR-168-AC-12")]
#[test]
fn an_undefined_terminal_predicate_is_reported_without_a_claim_predicate() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let body = "terminal Done using v on C when { remainder(3 - self.value) = 0 };\n\
        possible AtThree using v over (c: C::Counter) { c.value = 3 }\n";
    let world = counter_kernel_world("", body);
    let mut result = run(
        world.request(&["c"], vec![world.item("AtThree")], no_samples()),
        &mut graph_output_owner,
    );
    let StateGraphOutcome::Undefined { stem, undefined } = &result.items[0][0].outcome else {
        panic!(
            "undefined terminal predicate: {:?}",
            result.items[0][0].outcome
        );
    };
    assert_eq!(stem.steps.len(), 3);
    let path_states = positions(&world, &["c"], stem);
    assert_eq!(
        world.value(path_states.last().expect("terminal state"), "c", "value"),
        3
    );
    assert_eq!(undefined.state_key, stem.steps[2].post_state);
    assert_eq!(undefined.predicate, None);
    assert!(undefined.locus.is_some());
    assert_eq!(undefined.transition, None);
    assert_eq!(
        undefined.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
}

/// FR-168-AC-13 (TC-612): the selected `Half` state constraint is evaluated
/// at each explored state and becomes undefined at `va = 2`.
#[trace("TC-612", "FR-168-AC-13")]
#[test]
fn an_undefined_selected_state_constraint_is_not_a_boundary() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let extra = "constraint Half using v on Config::ConfigVersion at current { \
        quotient(2 - self.versionNumber) >= 1 }\n";
    let world = config_kernel_world_over(extra, REACHES_TWO, &["a"], &[vec![0]]);
    let mut request = world.request(&["a"], vec![world.item("ReachesTwo")], no_samples());
    request.reductions.constraint = Some("Half".to_owned());
    let mut result = run(request, &mut graph_output_owner);
    let StateGraphOutcome::Undefined { stem, undefined } = &result.items[0][0].outcome else {
        panic!(
            "undefined state constraint: {:?}",
            result.items[0][0].outcome
        );
    };
    // The universe is `{a}` alone, so each state holds one version.
    let versions: Vec<i64> = positions(&world, &["a"], stem)
        .iter()
        .map(|state| world.value(state, "a", "versionNumber"))
        .collect();
    assert_eq!(versions, vec![0, 1, 2]);
    assert_eq!(undefined.state_key, stem.steps[1].post_state);
    assert_eq!(undefined.predicate, None);
    assert!(undefined.locus.is_some());
    assert_eq!(undefined.transition, None);
    let at = node_of(&result, undefined.state_key.clone());
    assert_eq!(
        result.graph.open.get(&at),
        Some(&OpenCause::UndecidedSuccessor)
    );
}

/// `narrow` refuses 3, outside its result type, so the predicate is refused at
/// the dead end.
const REFUSED_WHEN: &str = "terminal Done using v on C when { narrow(self.value) = 0 };\n";
/// A second alias of the counter, for a second `terminal` declaration.
const SECOND_ALIAS: &str = "model N = \"test/counter\";\n";
/// Claims over the counter, whose one dead end is `value = 3`.
const COUNTER_CLAIMS: &str = "possible AtThree using v over (c: C::Counter) { c.value = 3 }\n\
     always possible CanReachThree using v over (c: C::Counter) { c.value = 3 }\n";

/// FR-168-AC-16 (TC-612): a refused `terminal when` leaves its dead end open
/// `UndecidedSuccessor` beside a false declaration and beside an undefined
/// one, since it may intend the state: no item is proved or refuted, the
/// deadlock-freedom item stays undecided (FR-124), and replay does not
/// reproduce an undefined evaluation there. With the refused declaration
/// false instead, the undefined one refutes. A declaration that intends the
/// state decides it, whatever the others read.
#[trace("TC-612", "FR-168-AC-16", "FSpec-FR-391-AC-13")]
#[test]
fn a_refused_terminal_predicate_opens_its_node_and_outranks_an_undefined_one() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    const UNDEFINED: &str = "terminal Stop using v on N when { remainder(3 - self.value) = 0 };\n";
    const FALSE: &str = "terminal Stop using v on N when { false };\n";
    const TRUE: &str = "terminal Stop using v on N when { true };\n";
    const DONE_FALSE: &str = "terminal Done using v on C when { false };\n";
    let world_of = |terminals: String| {
        counter_kernel_world(SECOND_ALIAS, &format!("{terminals}{COUNTER_CLAIMS}"))
    };
    let three = |world: &World| {
        state_key_where(world, &["c"], |state| world.value(state, "c", "value") == 3)
    };

    // Refused beside a false or an undefined declaration: whether the state
    // is intended is not known.
    let mut witness = None;
    for sibling in [FALSE, UNDEFINED] {
        let world = world_of(format!("{REFUSED_WHEN}{sibling}"));
        for claim in ["AtThree", "CanReachThree"] {
            let over = bound_to(&world, &["c"], "c");
            let mut request = world.request(
                &["c"],
                vec![StateGraphItem::for_binding(world.claim(claim), over)],
                no_samples(),
            );
            request.deadlock_freedom = true;
            let mut result = run(request, &mut graph_output_owner);
            let open = BTreeSet::from([OpenCause::UndecidedSuccessor]);
            match &result.items[0][0].outcome {
                StateGraphOutcome::WitnessedUnchecked {
                    paths,
                    open: causes,
                    ..
                } => {
                    assert_eq!((claim, causes), ("AtThree", &open), "{sibling}");
                    witness = Some(copy_path(&paths[0].path));
                }
                outcome => {
                    assert_eq!(claim, "CanReachThree", "{sibling}");
                    assert_outcome_fields(
                        outcome,
                        &StateGraphOutcome::NoDecision {
                            end: RunEnd::Completed,
                            open,
                        },
                        &mut graph_output_owner,
                    );
                }
            }
            let at = node_of(&result, three(&world));
            assert_eq!(
                result.graph.open,
                BTreeMap::from([(at, OpenCause::UndecidedSuccessor)])
            );
            assert!(matches!(
                result.deadlock,
                Some(ModelCheckOutcome::Undecided { .. })
            ));
        }
    }

    // With no refused declaration the undefined one refutes, and replays.
    let decided = world_of(format!("{DONE_FALSE}{UNDEFINED}"));
    let over = bound_to(&decided, &["c"], "c");
    let settled = settle_undefined(&decided, &["c"], "AtThree", &over, &mut graph_output_owner);
    let StateGraphOutcome::Undefined { undefined, .. } = &settled.run.items[0][0].outcome else {
        panic!("undefined: {:?}", settled.run.items[0][0].outcome);
    };
    assert_eq!(undefined.state_key, three(&decided));
    assert!(matches!(
        settled.records[0][0].value().native_value(),
        TerminalValue::Refuted
    ));

    // Beside the refused one, the same evidence does not reproduce.
    let world = world_of(format!("{REFUSED_WHEN}{UNDEFINED}"));
    let stem = witness.expect("`AtThree` has a witness to `value = 3`");
    let model = system(&world, &["c"]);
    let dead_end = positions(&world, &["c"], &stem)
        .pop()
        .expect("the stem ends at the dead end");
    let TerminalClass::Undecided { model: refused } = model
        .terminal_class(&dead_end, false, &mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
    else {
        panic!("a refused declaration leaves the state undecided");
    };
    // `Stop` is the identity's other declaration.
    let stop = TerminalModel::new(refused.identity(), "N").with_ordinal(1 - refused.ordinal());
    let forged = GraphUndefined {
        predicate: None,
        transition: None,
        state_key: three(&world),
        locus: model.terminal_locus(&stop),
        cause: fsl_eval::temporal::UndefinedCause::Kernel(
            filament_exact::Undefined::DivisionByZero,
        ),
    };
    assert!(forged.locus.is_some());
    let replayed = world
        .replay_evidence(
            world.claim("AtThree"),
            GraphEvidence::Undefined {
                stem,
                undefined: forged,
                over: vec![bound_to(&world, &["c"], "c")],
            },
            &["c"],
            ReplayLimits::default(),
        )
        .expect("the evidence is replayed");
    assert!(
        matches!(
            replayed.settlement,
            GraphReplaySettlement::Inconclusive(DisagreementCause::Verdicts { .. })
        ),
        "{:?}",
        replayed.settlement
    );

    // A declaration that intends the state decides it.
    for terminals in [
        format!("{REFUSED_WHEN}{TRUE}"),
        format!("terminal Done using v on C when {{ remainder(3 - self.value) = 0 }};\n{TRUE}"),
    ] {
        let world = world_of(terminals);
        let mut result = run(
            world.request(
                &["c"],
                vec![world.item("AtThree"), world.item("CanReachThree")],
                no_samples(),
            ),
            &mut graph_output_owner,
        );
        assert!(result.graph.open.is_empty());
        assert!(matches!(
            result.items[0][0].outcome,
            StateGraphOutcome::Witnessed { .. }
        ));
        assert!(matches!(
            result.items[1][0].outcome,
            StateGraphOutcome::Holds { .. }
        ));
    }
}

fn terminal_alias_world(terminals: &str, possible_item: &str, extra_functions: &str) -> World {
    let model = Model {
        package: "test/terminal",
        alias: "M",
        object: "Vault",
        population: "vaults",
        symmetric: false,
        fields: vec![Field {
            name: "l",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["l"],
        }],
    };
    let body = format!(
        "model N = \"test/terminal\";\n\
         function q using v(x: Integer): Integer pure {{ 6 mod x }}\n\
         {extra_functions}\
         pre CanStep using v on M::Vault::step {{ self.l < 1 }}\n\
         post Stepped using v on M::Vault::step {{ self.l = pre(self.l) + 1 }}\n\
         {terminals}\n\
         {possible_item}\n"
    );
    World::kernel(model, &body, &[&[("v", &[("l", 1)])]])
}

/// FR-391-AC-13: an unknown terminal keeps the completed node open; a witness
/// does not make the possible item proved while well-definedness is unchecked.
#[trace("FSpec-FR-391-AC-13")]
#[test]
fn an_unknown_terminal_keeps_a_possible_witness_unchecked() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let body = "terminal Done using v on C when { remainder(3 - self.value) = 0 };\n\
         terminal Stop using v on N when { narrow(self.value) = 0 };\n\
         possible AlwaysTrue using v over (c: C::Counter) { true }\n";
    let world = counter_kernel_world(SECOND_ALIAS, body);
    let request = world.request(&["c"], vec![world.item("AlwaysTrue")], no_samples());
    let settled = world
        .settle_requested_graph(request, &mut graph_output_owner, &Cancel::new())
        .expect("the state-graph run and witness replay complete");

    assert!(matches!(
        settled.run.items[0][0].outcome,
        StateGraphOutcome::WitnessedUnchecked { .. }
    ));
    crate::state_graph::assert_terminal_fields(
        settled.records[0][0].value(),
        &(TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::WellDefinednessUnchecked {
            sources: vec![WitnessSource::Explored],
        })),
        &mut graph_output_owner,
    );
    assert_eq!(settled.records[0][0].basis(), SettlementBasis::Unsettled);
    let unknown = state_key_where(&world, &["c"], |state| {
        world.value(state, "c", "value") == 3
    });
    assert_eq!(
        settled.run.graph.open.get(&node_of(&settled.run, unknown)),
        Some(&OpenCause::UndecidedSuccessor)
    );
}

/// FR-391-AC-16: with no possible witness, a refused terminal declaration
/// keeps the terminal node open and settles the item as undecided-successor.
#[trace("FSpec-FR-391-AC-16")]
#[test]
fn an_unknown_terminal_refuses_a_no_witness_possible_item_as_undecided() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = terminal_alias_world(
        "terminal Done using v on M when { q(1 - self.l) = 0 };\n\
         terminal Stop using v on N when { narrow(self.l) = 0 };",
        "possible Never using v over (x: M::Vault) { false }",
        "function narrow using v(x: Integer): Int[0, 0] pure { x }\n",
    );
    let request = world.request(&["v"], vec![world.item("Never")], no_samples());
    let settled = world
        .settle_requested_graph(request, &mut graph_output_owner, &Cancel::new())
        .expect("the completed state-graph run settles");

    crate::state_graph::assert_outcome_fields(
        &(settled.run.items[0][0].outcome),
        &(StateGraphOutcome::NoDecision {
            end: RunEnd::Completed,
            open: BTreeSet::from([OpenCause::UndecidedSuccessor]),
        }),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        settled.records[0][0].value(),
        &(TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::UndecidedSuccessor)),
        &mut graph_output_owner,
    );

    let terminal_path = ModelPath {
        initial: 0,
        steps: expected_steps(&world, &["v"], 0, &[]),
    };
    let terminal_state = positions(&world, &["v"], &terminal_path)
        .pop()
        .expect("the terminal state follows the one step");
    let TerminalClass::Undecided { model } = system(&world, &["v"])
        .terminal_class(
            &terminal_state,
            false,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
    else {
        panic!("the refused second declaration makes the terminal unknown");
    };
    assert_eq!((model.label(), model.ordinal()), ("N", 0));
}

/// FR-391-AC-15 / FR-366-AC-12: an intended terminal declaration wins over
/// another alias's undefined predicate in either alias placement.
#[trace("FSpec-FR-391-AC-15", "FSpec-FR-366-AC-12")]
#[test]
fn an_intended_terminal_alias_settles_a_possible_item_with_undefined_sibling() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    for terminals in [
        "terminal Done using v on M when { q(1 - self.l) = 0 };\n\
         terminal Stop using v on N when { true };",
        "terminal Done using v on N when { q(1 - self.l) = 0 };\n\
         terminal Stop using v on M when { true };",
    ] {
        let world = terminal_alias_world(
            terminals,
            "possible AlwaysTrue using v over (x: M::Vault) { true }",
            "",
        );
        let request = world.request(&["v"], vec![world.item("AlwaysTrue")], no_samples());
        let settled = world
            .settle_requested_graph(request, &mut graph_output_owner, &Cancel::new())
            .expect("the state-graph run and witness replay complete");

        assert!(settled.run.graph.open.is_empty());
        assert!(matches!(
            settled.run.items[0][0].outcome,
            StateGraphOutcome::Witnessed { .. }
        ));
        assert!(matches!(
            settled.records[0][0].value().native_value(),
            TerminalValue::Proved { .. }
        ));
        assert_eq!(
            settled.records[0][0].basis(),
            SettlementBasis::DecisiveWitness
        );
    }
}

/// FR-391-AC-17: when every terminal declaration is undefined, undefined
/// evidence naming the first declaration replays and refutes the item.
#[trace("FSpec-FR-391-AC-17")]
#[test]
fn undefined_terminal_aliases_refute_with_replayed_first_declaration() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = terminal_alias_world(
        "terminal Done using v on M when { q(1 - self.l) = 0 };\n\
         terminal Stop using v on N when { q(1 - self.l) = 0 };",
        "possible Never using v over (x: M::Vault) { false }",
        "",
    );
    let over = bound_to(&world, &["v"], "v");
    let settled = settle_undefined(&world, &["v"], "Never", &over, &mut graph_output_owner);
    let StateGraphOutcome::Undefined { stem, undefined } = &settled.run.items[0][0].outcome else {
        panic!(
            "both terminal predicates are undefined: {:?}",
            settled.run.items[0][0].outcome
        );
    };

    crate::state_graph::assert_end_fields(
        &(settled.run.graph.end),
        &(RunEnd::Completed),
        &mut graph_output_owner,
    );
    assert!(matches!(
        settled.records[0][0].value().native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(
        settled.records[0][0].basis(),
        SettlementBasis::DecisiveCounterexample
    );
    assert_eq!(undefined.predicate, None);
    assert_eq!(
        undefined.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    let terminal_state = positions(&world, &["v"], stem)
        .pop()
        .expect("terminal state is the initial state");
    let model_system = system(&world, &["v"]);
    let TerminalClass::Undefined {
        model: first_terminal,
        ..
    } = model_system
        .terminal_class(
            &terminal_state,
            false,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
    else {
        panic!("the first declaration defines the undefined terminal row");
    };
    assert_eq!((first_terminal.label(), first_terminal.ordinal()), ("M", 0));
    assert_eq!(
        undefined.locus,
        model_system.terminal_locus(&first_terminal)
    );
    assert_eq!(world.value(&terminal_state, "v", "l"), 1);
    assert!(matches!(
        settled.records[0][0].undefined(),
        Some(evidence) if evidence == undefined
    ));
}

/// `Low` holds only at `versionNumber = 0`.
const LOW: &str = "invariant Bounded using v on Config::ConfigVersion at current { \
     self.versionNumber <= 3 }\n\
     constraint Low using v on Config::ConfigVersion at current { self.versionNumber <= 0 }\n";

/// FR-167-AC-7 (TC-592), FR-169-AC-19 (TC-594): a state where the selected
/// constraint is false, the initial one included, is stored, open
/// `ConstraintBoundary` and never expanded; the item and the
/// deadlock-freedom item settle `ConstraintReached`.
#[trace("TC-592", "FR-167-AC-7")]
#[trace("TC-594", "FR-169-AC-19")]
#[test]
fn a_boundary_state_of_the_selected_constraint_is_open_and_never_expanded() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    for (start, stored) in [(0, 2), (1, 1)] {
        let world = config_world_over(LOW, REACHES_TWO, &["a"], &[vec![start]]);
        let mut request = world.request(&["a"], vec![world.item("ReachesTwo")], no_samples());
        request.reductions.constraint = Some("Low".to_owned());
        request.deadlock_freedom = true;
        let settled = world
            .settle_requested_graph(request, &mut graph_output_owner, &Cancel::new())
            .expect("the subject is checked");
        let result = &settled.run;
        assert_eq!(result.graph.nodes.len(), stored);
        assert_eq!(result.graph.edges.len(), stored - 1);
        let boundary = node_of(
            result,
            state_key_where(&world, &["a"], |state| {
                world.value(state, "a", "versionNumber") == 1
            }),
        );
        assert_eq!(
            result.graph.open,
            BTreeMap::from([(boundary, OpenCause::ConstraintBoundary)])
        );
        crate::state_graph::assert_outcome_fields(
            &(result.items[0][0].outcome),
            &(StateGraphOutcome::NoDecision {
                end: RunEnd::Completed,
                open: BTreeSet::from([OpenCause::ConstraintBoundary]),
            }),
            &mut graph_output_owner,
        );
        assert!(matches!(
            result.deadlock,
            Some(ModelCheckOutcome::Reduction {
                cause: fsl_replay::ReductionCause::ConstraintReached { boundary_states: 1 },
                ..
            })
        ));
        crate::state_graph::assert_terminal_fields(
            settled.records[0][0].value(),
            &(fsl_replay::TerminalValue::Inconclusive(
                fsl_replay::InconclusiveCause::ConstraintReached { boundary_states: 1 },
            )),
            &mut graph_output_owner,
        );
    }
}

/// FR-167-AC-7 (TC-592): a name that is no `constraint` clause, an invariant
/// or a postcondition included, is refused before any expansion.
#[trace("TC-592", "FR-167-AC-7")]
#[test]
fn a_state_graph_request_naming_no_constraint_is_refused() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world_over(LOW, REACHES_TWO, &["a"], &[vec![0]]);
    for name in ["Absent", "Bounded", "Advance"] {
        let mut request = world.request(&["a"], vec![world.item("ReachesTwo")], no_samples());
        request.reductions.constraint = Some(name.to_owned());
        let refused = check_state_graph(request, &mut crate::route::TestRoot::new().exec());
        assert!(
            matches!(
                &refused,
                Err(ModelCheckRefusal::UnknownConstraint { name: refused }) if refused == name
            ),
            "{name}: {refused:?}"
        );
    }
}

/// FR-168-AC-6: `ReachesTwo` with `witness_samples` 64 and with 0 both
/// return `Witnessed`, with `Sampled` and `Explored` sources.
#[trace("TC-593", "FR-168-AC-6")]
#[test]
fn phase_zero_changes_the_source_never_the_outcome_kind() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    for (limits, sampled) in [(ModelCheckLimits::default(), true), (no_samples(), false)] {
        let mut result = run(
            world.request(AB, vec![world.item("ReachesTwo")], limits),
            &mut graph_output_owner,
        );
        for instance in &result.items[0] {
            let StateGraphOutcome::Witnessed { paths, .. } = &instance.outcome else {
                panic!("witnessed: {:?}", instance.outcome);
            };
            assert_eq!(
                matches!(paths[0].source, WitnessSource::Sampled(_)),
                sampled
            );
        }
    }
}

/// FR-168-AC-9: `Fork`'s `possible x.pos = 4` with phase 0 off under horizon
/// 2: `pos = 3` is open, and the explored witness descends the distance to
/// the target, `toB, fromB`, not to the nearest open node through `toA`; the
/// outcome is `WitnessedUnchecked`.
#[trace("TC-619", "FR-168-AC-9")]
#[test]
fn an_explored_witness_descends_toward_the_target_not_an_open_node() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = fork_world("possible Four using v over (x: F::Fork) { x.pos = 4 }\n");
    let mut request = world.request(&["f"], vec![world.item("Four")], no_samples());
    request.max_depth = Some(2);
    let mut result = run(request, &mut graph_output_owner);
    let at = |pos| {
        node_of(
            &result,
            state_key_where(&world, &["f"], |state| {
                world.value(state, "f", "pos") == pos
            }),
        )
    };
    assert_eq!(result.graph.open.get(&at(3)), Some(&OpenCause::MaxDepth));
    // The premise: `toA` precedes `toB` in canonical order, and `pos = 1`
    // and `pos = 2` are both one edge from the open node or the target.
    assert_eq!(
        edge_names(&result, result.graph.initial()[0]),
        ["toA", "toB"]
    );
    let targets = |node: StateGraphNodeIndex| -> Vec<StateGraphNodeIndex> {
        result
            .graph
            .outgoing(node)
            .map(|edge| edge.target)
            .collect()
    };
    assert_eq!(targets(at(1)), vec![at(3)]);
    assert_eq!(targets(at(2)), vec![at(4)]);
    assert!(matches!(
        result.graph.reading(at(4), 0, 0, PredicateRole::Target),
        Some(PredicateReading::True)
    ));
    let StateGraphOutcome::WitnessedUnchecked { paths, end, open } = &result.items[0][0].outcome
    else {
        panic!("unchecked: {:?}", result.items[0][0].outcome);
    };
    crate::state_graph::assert_end_fields(&(*end), &(RunEnd::Completed), &mut graph_output_owner);
    assert_eq!(*open, BTreeSet::from([OpenCause::MaxDepth]));
    assert_eq!(names(&paths[0].path.steps), ["toB", "fromB"]);
    let last = positions(&world, &["f"], &paths[0].path)
        .pop()
        .expect("a state");
    assert_eq!(world.value(&last, "f", "pos"), 4);
}

/// The bound object of each instance of item `index`, in instance order.
fn bound<'a>(result: &'a StateGraphRun, index: usize) -> Vec<Option<&'a ObjectReference>> {
    result.items[index]
        .iter()
        .map(|instance| instance.over.as_ref())
        .collect()
}

pub(crate) fn copy_bound_reference(reference: &Option<ObjectReference>) -> Option<ObjectReference> {
    let bounds = fixture_bounds();
    let storage = fixture_storage();
    reference.as_ref().map(|reference| {
        let universe = filament_exact::UniverseId::construct(
            reference.universe().root_type().clone(),
            &bounds,
            &storage,
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
        let object_type = reference
            .object_type()
            .checked_copy(&bounds, &storage)
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        let object = filament_exact::ObjectId::construct(
            reference.object().as_str().to_owned(),
            &bounds,
            &storage,
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
        ObjectReference::construct(universe, object_type, object)
    })
}

/// FR-125's Instancing for state-graph claims, over ADR-018 section 6's
/// subject (universe `{a, b}`): the claims `ReachesTwo` and `ReachesThree` each yield two
/// instances, `a` then `b`, and `possible Anything using v { true }` with no
/// `over` yields one instance with no bound object. `ReachesTwo`, checked
/// once, yields `a`, `b` over `{a, b}` and `a` over a subject whose universe
/// is `{a}`, without being re-checked; a subject with an empty universe gives
/// it no instance.
#[trace("TC-520", "FR-125-AC-7")]
#[test]
fn a_state_graph_claim_is_instanced_over_the_subjects_universe() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let claims = format!("{REACHES_TWO}{REACHES_THREE}possible Anything using v {{ true }}\n");
    let at = |value| [("versionNumber", value)];
    let (zero_a, zero_b) = (at(0), at(0));
    let world = World::new(
        config_version(),
        &format!("{}{claims}", crate::graph_world::CONFIG_CONTRACT),
        &[&[("a", &zero_a), ("b", &zero_b)], &[("a", &zero_a)]],
    );
    let mut over = |keys: &[&str], snapshot: usize, names: &[&str]| {
        let items = names.iter().map(|name| world.item(name)).collect();
        let mut request = world.request(keys, items, no_samples());
        request.subject.simulation.initial = vec![world.initial[snapshot].clone()];
        run(request, &mut graph_output_owner)
    };
    let result = over(AB, 0, &["ReachesTwo", "ReachesThree", "Anything"]);
    let both_owned = vec![world.reference("a"), world.reference("b")];
    let both = both_owned.iter().map(Some).collect::<Vec<_>>();
    assert_eq!(bound(&result, 0), both);
    assert_eq!(bound(&result, 1), both);
    assert_eq!(bound(&result, 2), vec![None]);

    // The same checked claim over a subject whose universe is `{a}`.
    let result = over(&["a"], 1, &["ReachesTwo"]);
    let reference = world.reference("a");
    assert_eq!(bound(&result, 0), vec![Some(&reference)]);

    // An empty universe over an empty snapshot.

    let none = config_world_over("", &claims, &[], &[vec![]]);
    let mut result = run(
        none.request(
            &[],
            vec![none.item("ReachesTwo"), none.item("Anything")],
            no_samples(),
        ),
        &mut graph_output_owner,
    );
    assert!(
        matches!(
            result.items[0].as_slice(),
            [outcome] if matches!(&outcome.outcome, StateGraphOutcome::NoInstance)
        ),
        "no-instance marker: {:?}",
        result.items[0]
    );
    assert_eq!(bound(&result, 1), vec![None]);
}

/// FSpec FR-331 `State`, FR-393 `ModelPath`, `Where` and `GraphStep`: graph
/// evidence writes each model state as `{key}`, from a settled run.
#[trace("FSpec-FR-393")]
#[test]
fn graph_evidence_states_match_the_provider_schema() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);
    let guard = "pre Guard using v on Config::ConfigVersion::attemptUpdate { \
        quotient(2 - self.versionNumber) >= 1 }\n";
    let world = config_replayable_kernel_world(guard, REACHES_TWO, &["a"], &[vec![0]]);
    let over = bound_to(&world, &["a"], "a");
    let settled = settle_undefined(&world, &["a"], "ReachesTwo", &over, &mut graph_output_owner);
    let StateGraphOutcome::Undefined { stem, undefined } = &settled.run.items[0][0].outcome else {
        panic!("an undefined evaluation");
    };
    let claim = world.claim("ReachesTwo");
    let wire = fsl_replay::graph_evidence_wire(
        &GraphEvidence::Undefined {
            stem: copy_path(stem),
            undefined: undefined.clone(),
            over: Vec::new(),
        },
        fsl_replay::StateGraphPropertyForm::Possible,
        None,
        None,
        claim.occurrence(),
    )
    .expect("the evidence is spelled");
    let key = |octets: &[u8]| {
        serde_json::json!({"key": base64::Engine::encode(
            &base64::engine::general_purpose::URL_SAFE_NO_PAD, octets)})
    };
    assert_eq!(
        wire["undefined"]["where"]["state_key"],
        key(undefined.state_key.as_bytes())
    );
    assert_eq!(
        wire["stem"]["steps"][0]["post_state"],
        key(stem.steps[0].post_state.as_bytes())
    );
    for (definition, instance) in [
        ("ModelPath", &wire["stem"]),
        ("Where", &wire["undefined"]["where"]),
        ("GraphStep", &wire["stem"]["steps"][0]),
    ] {
        let schema = crate::provider_schema_support::provider_definition(definition);
        if let Err(errors) = schema.validate(instance) {
            let errors: Vec<_> = errors
                .map(|error| format!("{} at {}", error, error.instance_path))
                .collect();
            panic!("{definition}: {errors:?}\n  instance: {instance}");
        };
    }
}

/// FR-170-AC-4: the replay resolves the claim from its envelope identity. The
/// initial trap of `ReachesThree` replays when the envelope names the claim's
/// own occurrence, and an envelope that names the same claim node at another
/// occurrence resolves no claim: the replay refuses at `claim_identity`. That
/// refusal comes from claim resolution, before `confirms_state_graph` runs: no
/// envelope built against a checked package reaches the confirmation with a
/// mismatching occurrence, so this vector does not exercise the confirmation.
#[trace("FR-170-AC-4")]
#[test]
fn a_state_graph_envelope_must_name_the_claims_own_occurrence() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(&format!("{REACHES_TWO}{REACHES_THREE}"), &[(0, 0)]);
    let claim = world.claim("ReachesThree");
    let occurrence = claim
        .occurrence()
        .expect("a checked claim has an occurrence");
    let evidence = GraphEvidence::Trap {
        stem: ModelPath {
            initial: 0,
            steps: Vec::new(),
        },
        closure: fsl_replay::TrapClosure::StateGraph,
        over: vec![ModelInstance {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            key: "a".to_owned(),
        }],
    };
    let mut replay_at = |key: &filament_semantic_value::provenance::OccurrenceKey| {
        let document = crate::fixture_ids::evidence_document(
            &world.package,
            world.subject(&["a", "b", "c"]).simulation,
            claim,
            &evidence,
        );
        world.replay_envelope(
            key,
            fsl_route::deadlock::ObligationKind::StateGraphAuthored(key.clone()),
            &["a", "b", "c"],
            document,
            &["a", "b", "c"],
            crate::graph_world::GraphReplayControls {
                limits: ReplayLimits::default(),
            },
        )
    };
    assert!(matches!(
        &(preserve_replay_stop(replay_at(occurrence))
            .expect("the claim's own occurrence replays")
            .settlement),
        GraphReplaySettlement::Reproduced
    ));
    let moved = filament_semantic_value::provenance::OccurrenceKey::new(
        occurrence.node().clone(),
        fsl_replay_base::test_support::fixture_origin("claim", occurrence.origin().ordinal() + 9),
    );
    assert!(matches!(
        replay_at(&moved),
        Err(fsl_replay::ReplayRefusal::ModelGraphMismatch {
            member: "claim_identity"
        })
    ));
}

/// FR-170-AC-4, hyper route: an envelope that names the hyper clause's own
/// occurrence is resolved to that clause (and confirmed against the package's
/// emitted bytes), so replay goes past `claim_identity`; the same node at a
/// moved ordinal resolves neither a claim nor a hyper clause and is refused
/// there. The document is a state-graph one, which the hyper route does not
/// replay, so the honest half asserts only where the refusal is not.
#[trace("FR-170-AC-4")]
#[test]
fn a_hyper_envelope_must_name_the_clauses_own_occurrence() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = crate::graph_world::temporal_config_world();
    let own = world.package.checked().hyper_clauses()[0]
        .occurrence()
        .expect("an assembled hyper clause has an occurrence")
        .clone();
    let claim = world.claim("ReachesTwo");
    let evidence = GraphEvidence::Trap {
        stem: ModelPath {
            initial: 0,
            steps: Vec::new(),
        },
        closure: fsl_replay::TrapClosure::StateGraph,
        over: Vec::new(),
    };
    let mut replay_at = |key: &filament_semantic_value::provenance::OccurrenceKey| {
        let document = crate::fixture_ids::evidence_document(
            &world.package,
            world.subject(&["a"]).simulation,
            claim,
            &evidence,
        );
        world.replay_envelope(
            key,
            fsl_route::deadlock::ObligationKind::StateGraphAuthored(key.clone()),
            &["a"],
            document,
            &["a"],
            crate::graph_world::GraphReplayControls {
                limits: ReplayLimits::default(),
            },
        )
    };
    let claim_identity = |result: Result<_, fsl_replay::ReplayRefusal>| {
        let result = preserve_replay_stop(result);
        matches!(
            &result,
            Err(fsl_replay::ReplayRefusal::ModelGraphMismatch {
                member: "claim_identity"
            })
        )
    };
    assert!(!claim_identity(replay_at(&own)));
    let moved = filament_semantic_value::provenance::OccurrenceKey::new(
        own.node().clone(),
        fsl_replay_base::test_support::fixture_origin("claim", own.origin().ordinal() + 9),
    );
    assert!(claim_identity(replay_at(&moved)));
}
