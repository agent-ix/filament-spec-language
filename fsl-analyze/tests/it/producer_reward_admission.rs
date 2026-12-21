// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own expected-reward subject admission (FR-1051 P-5,
//! QSL-3501), checked against values written from the models' declarations.

use crate::prob_world::{Model, Operation, World};
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::analyze::{
    admit_expected_reward_subject, admit_expected_reward_subject_with_identity,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::{ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityDocumentLimits};
use fsl_replay_base::test_support::prelude::FixtureContext;
use ix_trace_rs::trace;

/// `Server.level` in `0..=99`: `grow` takes 0 to 99 at cost 3, and with
/// `back` the server returns from 99 to 0 at cost 1. `scheduler` is the
/// claim's scheduler, `terminal` whether 99 is a terminal state.
fn server(scheduler: &str, back: bool, terminal: bool) -> World {
    let package = "test/producer-reward";
    let mut operations = vec![Operation {
        name: "grow",
        parameters: vec![],
        modifies: vec!["level"],
        deletes: false,
    }];
    let mut body = String::from(
        "pre Live using v on M::Server::grow { self.level = 0 }\n\
         post Grown using v on M::Server::grow { self.level = 99 }\n\
         reward cost on Server::grow = 3;\n",
    );
    let mut weights = String::from("weight Server::grow = 1;");
    if back {
        operations.push(Operation {
            name: "back",
            parameters: vec![],
            modifies: vec!["level"],
            deletes: false,
        });
        body.push_str(
            "pre Top using v on M::Server::back { self.level = 99 }\n\
             post Reset using v on M::Server::back { self.level = 0 }\n\
             reward cost on Server::back = 1;\n",
        );
        weights.push_str(" weight Server::back = 1;");
    }
    if terminal {
        body.push_str("terminal Done using v on M when { self.level = 99 };\n");
    }
    body.push_str(&format!(
        "workload Steady on M {{ {weights} }}\n\
         probabilistic Cost using inf on M over (s: M::Server) under {scheduler} on origin \
         {{ expected accumulate cost until holds(s.level = 99) <= 3 }}"
    ));
    World::new(&Model {
        package,
        object: "Server",
        population: "servers",
        key: "s",
        integers: vec![("Level", 0, 99)],
        fields: vec![("level", format!("ix://{package}/Level"))],
        operations,
        body,
        initial: serde_json::json!({"level": {"integer": "0"}}),
    })
}

fn limits() -> ProbabilityDocumentLimits {
    ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 16_000_000,
        states: 100,
        edges: 100,
        scalar_bits: 128,
        state_edge_visits: fsl_analyze::exact_probabilistic::ExactProbLimits::default()
            .max_state_edge_visits,
    }
}

fn read(
    world: &World,
    limits: ProbabilityDocumentLimits,
    identity: IdentityLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    let root = crate::route::TestRoot::new();
    let system = ModelSystem::new(world.subject().simulation, &mut root.exec()).unwrap();
    let item_root = crate::route::TestRoot::with_cancel(cancel);
    let mut item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        item_root.exec(),
        limits.state_edge_visits,
    );
    admit_expected_reward_subject_with_identity(
        &system,
        world.claim("Cost"),
        limits,
        cancel,
        &mut item,
        identity,
    )
}

fn admit(world: &World, limits: ProbabilityDocumentLimits) -> Result<(), ProbabilityDocumentError> {
    let root = crate::route::TestRoot::new();
    let system = ModelSystem::new(world.subject().simulation, &mut root.exec()).unwrap();
    let cancel = Cancel::new();
    let root = crate::route::TestRoot::with_cancel(&cancel);
    let mut item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        root.exec(),
        limits.state_edge_visits,
    );
    admit_expected_reward_subject(&system, world.claim("Cost"), limits, &cancel, &mut item)
}

/// The three profiles each admit their subject: a terminating workload
/// subject (acyclic), a workload subject that returns from 99 (cyclic
/// DTMC, one choice at each live state), and the same model over every
/// scheduler (cyclic MDP).
#[trace("FR-1051-AC-26")]
#[test]
fn each_reward_profile_admits_its_subject() {
    let cases = [
        server("Steady", false, true),
        server("Steady", true, false),
        server("every scheduler", true, false),
    ];
    for world in &cases {
        admit(world, limits()).expect("profile admits its expected-reward subject");
    }
}

/// The terminating subject has two states (level 0 and level 99) and one
/// positive edge, at cost 3.
#[trace("FR-1051-AC-26")]
#[test]
fn the_ceilings_stop_at_the_hand_counted_subject() {
    let world = server("Steady", false, true);
    let with = |change: fn(&mut ProbabilityDocumentLimits)| {
        let mut limits = limits();
        change(&mut limits);
        limits
    };
    admit(&world, with(|limits| limits.states = 2)).expect("state ceiling admits exact graph");
    assert!(matches!(
        admit(&world, with(|limits| limits.states = 1)),
        Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::States,
            bound: 1,
            actual: 2
        })
    ));
    admit(&world, with(|limits| limits.edges = 1)).expect("edge ceiling admits exact graph");
    assert!(matches!(
        admit(&world, with(|limits| limits.edges = 0)),
        Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::Edges,
            bound: 0,
            actual: 1
        })
    ));
    // Cost 3 needs two bits.
    admit(&world, with(|limits| limits.scalar_bits = 2)).expect("scalar ceiling admits cost");
    assert!(matches!(
        admit(&world, with(|limits| limits.scalar_bits = 1)),
        Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::RationalBits,
            bound: 1,
            actual: 2
        })
    ));
}

#[trace("FR-1051-AC-26")]
#[test]
fn identity_ceiling_and_cancellation_are_typed_refusals() {
    let world = server("Steady", false, true);
    let producer = read(
        &world,
        limits(),
        IdentityLimits { input_bytes: 0 },
        &Cancel::new(),
    );
    assert!(matches!(
        &producer,
        Err(ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Limit(exceeded)
        )) if exceeded.configured_bound() == 0
    ));
    let stopped = FixtureContext::new().with_deadline();
    let producer = read(&world, limits(), IdentityLimits::default(), stopped.bounds().cancel());
    assert!(matches!(
        producer,
        Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
    ));
}
