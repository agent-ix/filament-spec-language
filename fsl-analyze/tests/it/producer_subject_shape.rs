// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own acyclicity reading (FR-1051 P-5, QSL-3501), checked
//! against values written from the models' declarations.
use crate::prob_world::{self, World};
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::analyze::{acyclic_model_graph, acyclic_model_graph_with_identity};
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::{
    ExactProbBuildIssue, ExactProbLimits, ProbabilityDocumentError, ProbabilityDocumentLimit,
};
use ix_trace_rs::trace;

const LINK_CLAIM: &str = "probabilistic Likely using ev on M over (m: M::Msg) under every scheduler on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n";

/// `Link`: each send raises `attempts` by one and stops at `delivered` or
/// `attempts = 2`, so the graph is s0 -> {delivered@1, lost@1}, lost@1 ->
/// {delivered@2, lost@2}: 5 states, and 8 positive edges (two sends with
/// two draws each, from the two live states).
const LINK_STATES: usize = 5;
const LINK_EDGES: usize = 8;

fn link() -> World {
    World::new(&prob_world::link(LINK_CLAIM))
}

/// `Health`: `tick` with no fault keeps `healthy`, a self-loop.
fn health() -> World {
    World::new(&prob_world::no_fault(""))
}

fn limits(states: usize, edges: usize) -> ExactProbLimits {
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = states;
    limits.model.limits.max_transitions = edges;
    limits
}

fn read(
    world: &World,
    limits: &ExactProbLimits,
    identity: IdentityLimits,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = crate::route::TestRoot::with_cancel(cancel);
    let mut item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        root.exec(),
        limits.max_state_edge_visits,
    );
    acyclic_model_graph_with_identity(&system, limits, cancel, &mut item, identity)
}

#[trace("FR-1051-AC-26")]
#[test]
fn a_terminating_subject_reads_acyclic_and_a_self_loop_cyclic() {
    let cancel = Cancel::new();
    let terminating = link();
    let system = ModelSystem::new(
        terminating.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = crate::route::TestRoot::with_cancel(&cancel);
    let limits = ExactProbLimits::default();
    let mut item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        root.exec(),
        limits.max_state_edge_visits,
    );
    assert!(acyclic_model_graph(&system, &limits, &cancel, &mut item).unwrap());
    let world = health();
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let mut item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        root.exec(),
        limits.max_state_edge_visits,
    );
    assert!(!acyclic_model_graph(&system, &limits, &cancel, &mut item).unwrap());
}

#[trace("FR-1051-AC-26")]
#[test]
fn the_state_and_edge_ceilings_stop_at_the_hand_counted_graph() {
    let cancel = Cancel::new();
    let world = link();
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = crate::route::TestRoot::with_cancel(&cancel);
    let read = |states, edges| {
        let limits = limits(states, edges);
        let mut item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
            root.exec(),
            limits.max_state_edge_visits,
        );
        acyclic_model_graph(&system, &limits, &cancel, &mut item)
    };
    assert!(read(LINK_STATES, LINK_EDGES).unwrap());
    assert!(
        matches!(read(LINK_STATES - 1, LINK_EDGES), Err(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::States, bound, actual }) if bound == (LINK_STATES - 1) as u64 && actual == LINK_STATES as u64)
    );
    assert!(
        matches!(read(LINK_STATES, LINK_EDGES - 1), Err(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::Edges, bound, actual }) if bound == (LINK_EDGES - 1) as u64 && actual == LINK_EDGES as u64)
    );
}

#[trace("FR-1051-AC-26")]
#[test]
fn identity_ceiling_undecided_successor_and_cancellation_are_typed_refusals() {
    let cancel = Cancel::new();
    let world = link();
    let producer = read(
        &world,
        &ExactProbLimits::default(),
        IdentityLimits { input_bytes: 0 },
        &cancel,
    );
    assert!(matches!(
        &producer,
        Err(ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Limit(exceeded)
        )) if exceeded.configured_bound() == 0
    ));

    let undetermined = World::new_with_mode(&prob_world::undetermined(""), CheckMode::Kernel);
    let producer = read(
        &undetermined,
        &ExactProbLimits::default(),
        IdentityLimits::default(),
        &cancel,
    );
    assert!(matches!(
        &producer,
        Err(ProbabilityDocumentError::Build(issue))
            if matches!(issue.as_ref(), ExactProbBuildIssue::UndecidedSuccessor)
    ));

    let stopped = fsl_replay_base::test_support::FixtureContext::new().with_deadline();
    let producer = read(
        &world,
        &ExactProbLimits::default(),
        IdentityLimits::default(),
        stopped.bounds().cancel(),
    );
    assert!(
        matches!(
            producer,
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
        ) || matches!(
            producer,
            Err(ProbabilityDocumentError::Stopped(ref record))
                if record.cause == fsl_foundation::stop_record::StopCause::Deadline
        )
    );
}
