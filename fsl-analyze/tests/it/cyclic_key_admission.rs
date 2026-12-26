// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cyclic and native admission exercise the actual bounded owner route.

use crate::prob_world::{Model, Operation, World};
use crate::route::TestRoot;
use filament_exact::{Cancel, CancelCause, ValueLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::analyze::{
    acyclic_model_graph, acyclic_model_graph_with_identity,
    admit_cyclic_eventual_subject_with_identity,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::stop_record::StopCause;
use fsl_foundation::Setting;
use fsl_replay::{ProbabilityDocumentError, ProbabilityDocumentLimits};
use fsl_replay_base::test_support::FixtureContext;
use ix_trace_rs::trace;

fn world() -> World {
    let package = "test/cyclic-key-growth";
    World::new(&Model {
        package, object: "Server", population: "servers", key: "s",
        integers: vec![("Level", 0, 99)],
        fields: vec![("level", format!("ix://{package}/Level"))],
        operations: vec![
            Operation { name: "grow", parameters: vec![], modifies: vec!["level"], deletes: false },
            Operation { name: "back", parameters: vec![], modifies: vec!["level"], deletes: false },
        ],
        body: "pre Live using v on M::Server::grow { self.level = 0 }\npost Grown using v on M::Server::grow { self.level = 99 }\npre Back using v on M::Server::back { self.level = 99 }\npost Backed using v on M::Server::back { self.level = 0 }\nprobabilistic Growth using inf on M over (s: M::Server) under every scheduler on origin { probability >= rational(1,2) [ eventually holds(s.level = 99) ] }".to_owned(),
        initial: serde_json::json!({"level":{"integer":"0"}}),
    })
}
fn limits() -> ProbabilityDocumentLimits {
    ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 16_000_000,
        states: 100,
        edges: 100,
        scalar_bits: 128,
        state_edge_visits: fsl_replay::ExactProbLimits::default().max_state_edge_visits,
    }
}
fn admit(
    world: &World,
    system: &ModelSystem<'_>,
    limits: ProbabilityDocumentLimits,
    identity: IdentityLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    admit_under(
        world,
        system,
        limits,
        identity,
        cancel,
        crate::route::value_limits(),
    )
}
/// [`admit`] under a context with `value` limits observing `cancel`.
fn admit_under(
    world: &World,
    system: &ModelSystem<'_>,
    limits: ProbabilityDocumentLimits,
    identity: IdentityLimits,
    cancel: &Cancel,
    value: ValueLimits,
) -> Result<(), ProbabilityDocumentError> {
    let root = TestRoot::with_limits(value, cancel);
    let item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        root.exec(),
        limits.state_edge_visits,
    );
    admit_cyclic_eventual_subject_with_identity(
        system,
        world.claim("Growth"),
        limits,
        cancel,
        &item,
        identity,
    )
}
fn identity_error(error: ProbabilityDocumentError, bound: u64) {
    let ProbabilityDocumentError::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(
        exceeded,
    )) = error
    else {
        panic!("must preserve the owner identity limit: {error:?}");
    };
    assert_eq!(exceeded.setting(), Setting::IdentityInputBytes);
    assert_eq!(exceeded.configured_bound(), bound);
    assert!(exceeded.actual() > u128::from(bound));
}

#[trace("TC-636", "FR-201-AC-26", "FR-282-AC-19")]
#[test]
fn cyclic_and_native_preserve_raw_post_and_full_key_identity_causes() {
    let world = world();
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let cancel = Cancel::new();
    let mut no_transport = limits();
    no_transport.bytes = 0;
    admit(
        &world,
        &system,
        no_transport,
        IdentityLimits::default(),
        &cancel,
    )
    .unwrap();
    // State level 99 needs seven representation bits; semantic edge masses
    // are one, so the probability arithmetic ceiling may still be one bit.
    let mut probability_bits = limits();
    probability_bits.scalar_bits = 1;
    admit(
        &world,
        &system,
        probability_bits,
        IdentityLimits::default(),
        &cancel,
    )
    .unwrap();
    let representation_bits = ValueLimits {
        integer_bits: 1,
        ..crate::route::value_limits()
    };
    let result = admit_under(
        &world,
        &system,
        limits(),
        IdentityLimits::default(),
        &cancel,
        representation_bits,
    );
    assert!(
        matches!(
            &result,
            Err(ProbabilityDocumentError::Build(issue))
                if matches!(&**issue, fsl_replay::ExactProbBuildIssue::Expansion(
                    fsl_eval::simulation::ExpansionFailure::Stopped(record)
                ) if record.cause == StopCause::ValueLimit
                    && record.setting == Some("value.integer_bits"))
        ),
        "one-bit representation admission result: {result:?}"
    );
    let pending_root = TestRoot::new();
    let pending_exec = fsl_replay_spine::route::route_ctx(
        pending_root.bounds(),
        filament_eval::StorageLimits {
            pending_bytes: 0,
            builder_bytes: crate::route::STORAGE_BYTES,
        },
    );
    let pending_item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        pending_exec,
        limits().state_edge_visits,
    );
    let pending_storage = admit_cyclic_eventual_subject_with_identity(
        &system,
        world.claim("Growth"),
        limits(),
        &cancel,
        &pending_item,
        IdentityLimits::default(),
    );
    assert!(
        matches!(
            &pending_storage,
            Err(ProbabilityDocumentError::Build(issue))
                if matches!(&**issue, fsl_replay::ExactProbBuildIssue::Expansion(
                    fsl_eval::simulation::ExpansionFailure::Stopped(record)
                ) if record.cause == StopCause::StorageLimit
                    && record.setting == Some("storage.session_bytes"))
        ),
        "pending storage admission result: {pending_storage:?}"
    );
    identity_error(
        admit(
            &world,
            &system,
            limits(),
            IdentityLimits { input_bytes: 0 },
            &cancel,
        )
        .unwrap_err(),
        0,
    );
    let raw = system
        .state_key(
            &system
                .try_initial(&mut TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &TestRoot::new().exec(),
        )
        .unwrap()
        .0;
    let bound = u64::try_from(raw.len()).unwrap();
    let native = fsl_replay::ExactProbLimits::default();
    let root = TestRoot::with_cancel(&cancel);
    let item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        root.exec(),
        native.max_state_edge_visits,
    );
    identity_error(
        acyclic_model_graph_with_identity(
            &system,
            &native,
            &cancel,
            &item,
            IdentityLimits { input_bytes: bound },
        )
        .unwrap_err(),
        bound,
    );
    let binding_exec = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        root.exec(),
        native.max_state_edge_visits,
    );
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Growth")).unwrap();
    let full = fsl_replay::model_product_key_with_budget(
        Some(&binding.reference),
        &raw,
        IdentityLimits::default(),
        &binding_exec.ctx(),
    )
    .unwrap();
    let bound = u64::try_from(full.as_bytes().len()).unwrap();
    identity_error(
        admit(
            &world,
            &system,
            limits(),
            IdentityLimits { input_bytes: bound },
            &cancel,
        )
        .unwrap_err(),
        bound,
    );
}

fn assert_requested_and_deadline_stops(
    run: impl Fn(&Cancel) -> Result<(), ProbabilityDocumentError>,
) {
    let live = FixtureContext::new();
    run(live.bounds().cancel()).unwrap();
    let requested = Cancel::new();
    requested.cancel(CancelCause::Requested);
    for (fixture, cause, stop) in [
        (
            FixtureContext::new().with_cancel(requested),
            CancelCause::Requested,
            StopCause::Cancelled,
        ),
        (
            FixtureContext::new().with_deadline(),
            CancelCause::Deadline,
            StopCause::Deadline,
        ),
    ] {
        let result = run(fixture.bounds().cancel());
        assert!(
            matches!(
                &result,
                Err(ProbabilityDocumentError::Cancelled(actual)) if *actual == cause
            ) || matches!(
                result,
                Err(ProbabilityDocumentError::Stopped(ref record))
                    if record.cause == stop
            ),
            "the owner preserves the caller stop: {result:?}"
        );
    }
}

#[trace("TC-636", "FR-201-AC-26", "FR-282-AC-19")]
#[test]
fn real_owner_route_preserves_storage_bounds_and_caller_cancellation() {
    let world = world();
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    assert_requested_and_deadline_stops(|cancel| {
        admit(&world, &system, limits(), IdentityLimits::default(), cancel)
    });
    assert_requested_and_deadline_stops(|cancel| {
        let root = TestRoot::with_cancel(cancel);
        let limits = fsl_replay::ExactProbLimits::default();
        let item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
            root.exec(),
            limits.max_state_edge_visits,
        );
        acyclic_model_graph(&system, &limits, cancel, &item).map(|_| ())
    });
    let mut storage = limits();
    storage.storage_bytes = 0;
    assert!(matches!(
        admit(
            &world,
            &system,
            storage,
            IdentityLimits::default(),
            &Cancel::new()
        ),
        Err(ProbabilityDocumentError::Limit {
            limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
            bound: 0,
            ..
        })
    ));
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        root.exec(),
        limits().state_edge_visits,
    );
    let initial = system
        .try_initial(&mut item.ctx_mut())
        .expect("the fixture native initial domain constructs");
    let raw = system
        .state_key_bytes_with_budget(&initial[0], IdentityLimits::default(), &item.ctx())
        .unwrap();
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Growth")).unwrap();
    let full = fsl_replay::model_product_key_with_budget(
        Some(&binding.reference),
        &raw,
        IdentityLimits::default(),
        &item.ctx(),
    )
    .unwrap();
    // The bytes one real raw/full key pair retains.
    let retained = u64::try_from(raw.len() + full.as_bytes().len()).unwrap();
    let mut cumulative = limits();
    cumulative.storage_bytes = retained;
    assert!(retained > 0);
    assert!(
        matches!(admit(&world, &system, cumulative, IdentityLimits::default(), &Cancel::new()),
        Err(ProbabilityDocumentError::Limit { limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes, bound, actual })
            if bound == retained && actual > retained),
        "a ceiling sufficient for one real raw/full key cannot reset for the rest of the graph"
    );
}
