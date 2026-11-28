// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own acyclicity reading (FR-1051 P-5, QSL-3501), checked
//! against values written from the models' declarations, then compared with
//! the checker's reading only here.
use crate::prob_world::{self, World};
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::analyze::{acyclic_model_graph, acyclic_model_graph_with_identity};
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::IdentityLimits;
use fsl_replay::{
    ExactProbBuildIssue, ExactProbLimits, ProbabilityDocumentError, ProbabilityDocumentLimit,
};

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

fn both(
    world: &World,
    limits: &ExactProbLimits,
    identity: IdentityLimits,
    cancel: &Cancel,
) -> (
    Result<bool, ProbabilityDocumentError>,
    Result<bool, ProbabilityDocumentError>,
) {
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let producer = acyclic_model_graph_with_identity(&system, limits, cancel, identity);
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let checker = fsl_replay::admit_acyclic_probabilistic_refutation_subject_with_identity(
        &system, limits, cancel, identity,
    );
    (producer, checker)
}

#[test]
fn a_terminating_subject_reads_acyclic_and_a_self_loop_cyclic() {
    let cancel = Cancel::new();
    let terminating = link();
    let system = ModelSystem::new(terminating.subject().simulation).unwrap();
    assert_eq!(
        acyclic_model_graph(&system, &ExactProbLimits::default(), &cancel),
        Ok(true)
    );
    let world = health();
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    assert_eq!(
        acyclic_model_graph(&system, &ExactProbLimits::default(), &cancel),
        Ok(false)
    );
    for world in [link(), health()] {
        let (producer, checker) = both(
            &world,
            &ExactProbLimits::default(),
            IdentityLimits::default(),
            &cancel,
        );
        assert_eq!(producer, checker);
    }
}

#[test]
fn the_state_and_edge_ceilings_stop_at_the_hand_counted_graph() {
    let cancel = Cancel::new();
    let world = link();
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let read = |states, edges| acyclic_model_graph(&system, &limits(states, edges), &cancel);
    assert_eq!(read(LINK_STATES, LINK_EDGES), Ok(true));
    assert_eq!(
        read(LINK_STATES - 1, LINK_EDGES),
        Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::States,
            bound: (LINK_STATES - 1) as u64,
            actual: LINK_STATES as u64,
        })
    );
    assert_eq!(
        read(LINK_STATES, LINK_EDGES - 1),
        Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::Edges,
            bound: (LINK_EDGES - 1) as u64,
            actual: LINK_EDGES as u64,
        })
    );
    for (states, edges) in [
        (LINK_STATES, LINK_EDGES),
        (LINK_STATES - 1, LINK_EDGES),
        (LINK_STATES, LINK_EDGES - 1),
    ] {
        let (producer, checker) = both(
            &world,
            &limits(states, edges),
            IdentityLimits::default(),
            &cancel,
        );
        assert_eq!(producer, checker);
    }
}

#[test]
fn identity_ceiling_undecided_successor_and_cancellation_are_typed_refusals() {
    let cancel = Cancel::new();
    let world = link();
    let (producer, checker) = both(
        &world,
        &ExactProbLimits::default(),
        IdentityLimits { input_bytes: 0 },
        &cancel,
    );
    assert!(matches!(
        &producer,
        Err(ProbabilityDocumentError::KeyEncoding(
            fsl_eval::simulation::EncodingRefusal::Limit(exceeded)
        )) if exceeded.configured_bound() == 0
    ));
    assert_eq!(producer, checker);

    let undetermined = World::new_with_mode(&prob_world::undetermined(""), CheckMode::Kernel);
    let (producer, checker) = both(
        &undetermined,
        &ExactProbLimits::default(),
        IdentityLimits::default(),
        &cancel,
    );
    assert!(matches!(
        &producer,
        Err(ProbabilityDocumentError::Build(issue))
            if **issue == ExactProbBuildIssue::UndecidedSuccessor
    ));
    assert_eq!(producer, checker);

    let stopped = Cancel::new();
    stopped.cancel(CancelCause::Deadline);
    let (producer, checker) = both(
        &world,
        &ExactProbLimits::default(),
        IdentityLimits::default(),
        &stopped,
    );
    assert_eq!(
        producer,
        Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
    );
    assert_eq!(producer, checker);
}
