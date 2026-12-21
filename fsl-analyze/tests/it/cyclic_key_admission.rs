// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cyclic and native admission exercise the actual bounded owner route.

use crate::prob_world::{Model, Operation, World};
use crate::route::TestRoot;
use filament_exact::{Cancel, CancelCause, ValueLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::analyze::{
    acyclic_model_graph, acyclic_model_graph_with_identity,
    admit_cyclic_eventual_subject_with_identity, claim_binding,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::stop_record::StopCause;
use fsl_foundation::Setting;
use fsl_replay::{ProbabilityDocumentError, ProbabilityDocumentLimits};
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
    let item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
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
    assert!(
        matches!(admit_under(&world, &system, limits(), IdentityLimits::default(), &cancel, representation_bits),
        Err(ProbabilityDocumentError::Stopped(ref record))
            if record.cause == StopCause::ValueLimit && record.setting == Some("value.integer_bits"))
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
    let item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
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
    let binding = claim_binding(&system, world.claim("Growth"))
        .unwrap()
        .unwrap();
    let full = fsl_replay::model_state_product_key(Some(&binding.reference), &raw).unwrap();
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

fn assert_mid_operation_cancellation(
    run: impl Fn(&Cancel) -> Result<(), ProbabilityDocumentError>,
) {
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, OnceLock};
    let polls = Arc::new(AtomicU32::new(0));
    let counted = Arc::clone(&polls);
    let live = Cancel::observing(move || {
        counted.fetch_add(1, Ordering::Relaxed);
    });
    run(&live).unwrap();
    let total = polls.load(Ordering::Relaxed);
    assert!(total > 2);
    for at in [1, total / 2, total] {
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let seen = Arc::new(AtomicU32::new(0));
        let count = Arc::clone(&seen);
        let cancel = Cancel::observing(move || {
            if count.fetch_add(1, Ordering::Relaxed) + 1 == at {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(CancelCause::Deadline);
            }
        });
        slot.set(cancel.clone()).unwrap();
        let result = run(&cancel);
        // A poll before the context's own reports the cancel cause; a poll
        // inside the context reports a deadline stop record.
        assert!(
            matches!(
                result,
                Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
            ) || matches!(
                result,
                Err(ProbabilityDocumentError::Stopped(ref record))
                    if record.cause == StopCause::Deadline
            ),
            "the callback preserves deadline cancellation: {result:?}"
        );
        assert!(
            seen.load(Ordering::Relaxed) >= at,
            "the owner may poll again while unwinding its typed stop"
        );
    }
}

#[trace("TC-636", "FR-201-AC-26", "FR-282-AC-19")]
#[test]
fn real_owner_route_preserves_cumulative_stops_and_mid_operation_cancellation() {
    let world = world();
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    assert_mid_operation_cancellation(|cancel| {
        admit(&world, &system, limits(), IdentityLimits::default(), cancel)
    });
    assert_mid_operation_cancellation(|cancel| {
        let root = TestRoot::with_cancel(cancel);
        let item =
            fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        acyclic_model_graph(
            &system,
            &fsl_replay::ExactProbLimits::default(),
            cancel,
            &item,
        )
        .map(|_| ())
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
    let exec = root.exec();
    let raw = system
        .state_key_bytes_with_budget(
            &system
                .try_initial(&mut TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            IdentityLimits::default(),
            &exec,
        )
        .unwrap();
    let binding = claim_binding(&system, world.claim("Growth"))
        .unwrap()
        .unwrap();
    let full = fsl_replay::model_product_key_with_budget(
        Some(&binding.reference),
        &raw,
        IdentityLimits::default(),
        &exec,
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
