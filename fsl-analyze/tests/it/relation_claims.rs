// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-179 (FSpec FR-400): explicit-state reachable-transition relation
//! checking and replay.

mod false_claim;

use crate::relation_claims_support::{
    initial_world, package_and_relation, package_and_relation_with_document,
    step_with_result_document, subjects, DETERMINISTIC,
};
use filament_exact::Cancel;
use fsl_analyze::model_check::{
    check_model_relation, check_model_relation_input, inject_spill_failure_once, FingerprintBits,
    FingerprintOptions, FingerprintSeed, ModelCheckRefusal, ModelRelationCheckRequest,
    ModelRelationInput, ModelRelationOutcome, ModelRelationRefusal,
};
use fsl_eval::simulation::model::{ModelRelationDescriptor, ModelSystem};
use fsl_eval::simulation::Limits;
use fsl_replay::{
    replay_model_relation_tuple, HyperCounterexampleKind, ModelCheckLimit, ModelCheckLimits,
    ModelRelationReplay, ModelTraceSettlement, ModelTraceValue,
};
use ix_trace_rs::trace;

use crate::counter::UNLIMITED;
use crate::hyper_world::Vault;

/// FR-179: the explicit checker exhausts the reachable transition product and
/// proves a relation that is invariant under the checked model's transitions.
#[trace("TC-604", "FR-179-AC-1")]
#[test]
fn a_holding_relation_is_checked_over_reachable_transition_tuples() {
    let (package, relation, document) = package_and_relation(Vault::Secure, DETERMINISTIC);
    let (packages, snapshots, initial) = initial_world(&document);
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: subjects(&package, &packages, &snapshots, &initial),
            limits: ModelCheckLimits::default(),
            max_depth: None,
            meter: UNLIMITED,
        },
        &Cancel::new(),
    )
    .expect("the relation check is admitted");
    let ModelRelationOutcome::Holds { stats, .. } = outcome else {
        panic!("the relation holds: {outcome:?}");
    };
    assert_eq!(stats.transitions, 8);
    assert_eq!(stats.relation_tuples, 64);
}

/// FR-179-AC-3 (TC-604): tuple limits and depth horizons preserve their
/// distinct stopping results.
#[trace("TC-604", "FR-179-AC-3")]
#[test]
fn relation_tuple_limit_and_depth_bound_are_reported() {
    let (package, relation, document) = package_and_relation(Vault::Secure, DETERMINISTIC);
    let (packages, snapshots, initial) = initial_world(&document);
    let limits = ModelCheckLimits {
        max_relation_tuples: 10,
        ..ModelCheckLimits::default()
    };
    let stopped = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: subjects(&package, &packages, &snapshots, &initial),
            limits,
            max_depth: None,
            meter: UNLIMITED,
        },
        &Cancel::new(),
    )
    .expect("the relation check is admitted");
    let ModelRelationOutcome::Stopped { limit, stats, .. } = stopped else {
        panic!("the relation tuple limit stops the run: {stopped:?}");
    };
    assert_eq!(
        limit.expect("a named limit").limit,
        ModelCheckLimit::MaxRelationTuples
    );
    assert_eq!(stats.relation_tuples, 10);

    let bounded = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: subjects(&package, &packages, &snapshots, &initial),
            limits: ModelCheckLimits::default(),
            max_depth: Some(1),
            meter: UNLIMITED,
        },
        &Cancel::new(),
    )
    .expect("the bounded relation check is admitted");
    let ModelRelationOutcome::BoundReached { depth, stats } = bounded else {
        panic!("the relation depth is inconclusive: {bounded:?}");
    };
    assert_eq!(depth, 1);
    assert_eq!(stats.transitions, 4);
    assert_eq!(stats.relation_tuples, 16);
}

/// A graph budget stops relation exploration without settling an incomplete
/// retained graph as holding.
#[trace("TC-604", "FR-179-AC-3")]
#[test]
fn state_budget_exhaustion_does_not_settle_holds() {
    let (package, relation, document) = package_and_relation(Vault::Secure, DETERMINISTIC);
    let (packages, snapshots, initial) = initial_world(&document);
    let limits = ModelCheckLimits {
        limits: Limits::default().with_max_states(1),
        ..ModelCheckLimits::default()
    };
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: subjects(&package, &packages, &snapshots, &initial),
            limits,
            max_depth: None,
            meter: UNLIMITED,
        },
        &Cancel::new(),
    )
    .expect("the bounded relation check is admitted");
    assert!(
        matches!(outcome, ModelRelationOutcome::Stopped { .. }),
        "a graph budget is inconclusive: {outcome:?}"
    );
}

/// FR-179: a violated relation returns a transition-pair counterexample
/// whose final transitions are checked by the relation-specific replay path.
#[trace("TC-604", "FR-179-AC-2")]
#[test]
fn a_violated_relation_returns_a_replayable_step_tuple() {
    let nondeterministic = "post Step using v on V::Vault::step { self.l = i or self.l = 1 - i }\n";
    let (package, relation, document) =
        package_and_relation(Vault::Custom(nondeterministic), DETERMINISTIC);
    let (packages, snapshots, initial) = initial_world(&document);
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: subjects(&package, &packages, &snapshots, &initial),
            limits: ModelCheckLimits::default(),
            max_depth: None,
            meter: UNLIMITED,
        },
        &Cancel::new(),
    )
    .expect("the relation check is admitted");
    let ModelRelationOutcome::Refuted { counterexample, .. } = outcome else {
        panic!("the transition relation is refuted: {outcome:?}");
    };
    assert_eq!(
        counterexample.kind,
        fsl_replay::HyperCounterexampleKind::StepTuple
    );
    let subject_values = subjects(&package, &packages, &snapshots, &initial);
    let subject = subject_values.first().expect("one alias subject");
    let systems = [
        ModelSystem::new(subject.simulation.clone()).expect("a model system"),
        ModelSystem::new(subject.simulation.clone()).expect("a model system"),
    ];
    let replay = replay_model_relation_tuple(
        &ModelRelationReplay {
            relation: &relation,
            package: &package,
            systems: systems.iter().collect(),
            meter: UNLIMITED,
            cancel: &Cancel::new(),
        },
        &counterexample,
    )
    .expect("the step tuple replays");
    assert!(matches!(
        replay,
        ModelTraceSettlement::Reproduced {
            value: ModelTraceValue::Truth(false),
            ..
        }
    ));
}

/// FR-179 binds result values even when distinct results reach the same state.
#[trace("TC-604", "FR-179-AC-2")]
#[test]
fn relation_tuple_witness_preserves_coalesced_operation_results() {
    let relation_text = "relation EqualResult using v over \
        (x: V::Vault::step, y: V::Vault::step) { x.result = y.result }";
    let (package, relation, document) = package_and_relation_with_document(
        step_with_result_document(),
        Vault::Custom("post Step using v on V::Vault::step { result = i and self.l = 0 }\n"),
        relation_text,
    );
    let (packages, snapshots, initial) = initial_world(&document);
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: subjects(&package, &packages, &snapshots, &initial),
            limits: ModelCheckLimits::default(),
            max_depth: None,
            meter: UNLIMITED,
        },
        &Cancel::new(),
    )
    .expect("the relation check is admitted");
    let ModelRelationOutcome::Refuted {
        counterexample,
        stats,
    } = outcome
    else {
        panic!("different result pairs refute equality: {outcome:?}");
    };
    assert_eq!(stats.transitions, 4);
    assert_eq!(
        counterexample.traces[0].results.last().cloned().flatten(),
        Some(r#"{"type":"integer","value":"0"}"#.to_owned())
    );
    assert_eq!(
        counterexample.traces[1].results.last().cloned().flatten(),
        Some(r#"{"type":"integer","value":"1"}"#.to_owned())
    );

    let subject_values = subjects(&package, &packages, &snapshots, &initial);
    let subject = subject_values.first().expect("one alias subject");
    let systems = [
        ModelSystem::new(subject.simulation.clone()).expect("a model system"),
        ModelSystem::new(subject.simulation.clone()).expect("a model system"),
    ];
    let replay = replay_model_relation_tuple(
        &ModelRelationReplay {
            relation: &relation,
            package: &package,
            systems: systems.iter().collect(),
            meter: UNLIMITED,
            cancel: &Cancel::new(),
        },
        &counterexample,
    )
    .expect("the result-specific transition tuple replays");
    assert!(matches!(
        replay,
        ModelTraceSettlement::Reproduced {
            value: ModelTraceValue::Truth(false),
            ..
        }
    ));
}

/// FR-179-AC-4: the first undefined tuple is a refutation and replays with
/// its division-by-zero cause intact.
#[trace("TC-610", "FR-179-AC-4")]
#[test]
fn an_undefined_relation_tuple_is_replayed_as_undefined() {
    let relation =
        "relation Div using v over (x: V::Vault::step, y: V::Vault::step) { 1 mod x.i >= y.i }";
    let (package, relation, document) = package_and_relation(Vault::Secure, relation);
    let (packages, snapshots, initial) = initial_world(&document);
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: subjects(&package, &packages, &snapshots, &initial),
            limits: ModelCheckLimits::default(),
            max_depth: None,
            meter: UNLIMITED,
        },
        &Cancel::new(),
    )
    .expect("the relation check is admitted");
    let ModelRelationOutcome::Refuted { counterexample, .. } = outcome else {
        panic!("division by zero refutes the relation: {outcome:?}");
    };
    let HyperCounterexampleKind::Undefined(undefined) = &counterexample.kind else {
        panic!("undefined tuple has an Undefined counterexample: {counterexample:?}");
    };
    assert_eq!(undefined.locus, fsl_replay::HyperLocus::RelationBody);
    assert!(matches!(
        undefined.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    ));
    assert_eq!(counterexample.traces[0].steps.len(), 1);

    let subject_values = subjects(&package, &packages, &snapshots, &initial);
    let subject = subject_values.first().expect("one alias subject");
    let systems = [
        ModelSystem::new(subject.simulation.clone()).expect("a model system"),
        ModelSystem::new(subject.simulation.clone()).expect("a model system"),
    ];
    let replay = replay_model_relation_tuple(
        &ModelRelationReplay {
            relation: &relation,
            package: &package,
            systems: systems.iter().collect(),
            meter: UNLIMITED,
            cancel: &Cancel::new(),
        },
        &counterexample,
    )
    .expect("the undefined tuple replays");
    assert!(matches!(
        replay,
        ModelTraceSettlement::Reproduced {
            value: ModelTraceValue::HyperUndefined(_),
            ..
        }
    ));
}

/// FR-126-AC-33/34: the source relation wrapper preserves the selected
/// fingerprint and spill controls while exact searches keep their certificate.
#[trace("TC-3244", "FR-126-AC-33", "FR-126-AC-34")]
#[test]
fn source_relation_route_preserves_spill_and_fingerprint_settlement() {
    let (package, relation, document) = package_and_relation(Vault::Secure, DETERMINISTIC);
    let (packages, snapshots, initial) = initial_world(&document);
    let run = |fingerprint, spill_memory_ceiling_bytes| {
        check_model_relation(
            ModelRelationCheckRequest {
                fingerprint,
                spill_memory_ceiling_bytes,
                relation: &relation,
                package: &package,
                subjects: subjects(&package, &packages, &snapshots, &initial),
                limits: ModelCheckLimits::default(),
                max_depth: None,
                meter: UNLIMITED,
            },
            &Cancel::new(),
        )
        .expect("source relation request is admitted")
    };

    let exact = run(None, None);
    let spilled = run(None, Some(1024));
    assert_eq!(spilled, exact);
    assert!(matches!(exact, ModelRelationOutcome::Holds { .. }));

    let selected = FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed: FingerprintSeed::from_hex(&"41".repeat(32)).expect("valid seed"),
    };
    let fingerprinted = run(Some(selected), None);
    let fingerprinted_spilled = run(Some(selected), Some(1024));
    assert_eq!(fingerprinted_spilled, fingerprinted);
    assert!(matches!(
        fingerprinted,
        ModelRelationOutcome::FingerprintComplete {
            fingerprint_bits: 64,
            fingerprint_seed,
            fingerprint_key_inputs,
            ..
        } if fingerprint_seed == [0x41; 32] && fingerprint_key_inputs > 0
    ));
}

/// FR-126-AC-33/34: fingerprinted refutations reconstruct exact state keys
/// for both relation-body falsehood and undefined evidence, then replay them.
#[trace(
    "TC-3244",
    "FR-126-AC-33",
    "FR-126-AC-34",
    "FR-179-AC-2",
    "FR-179-AC-4"
)]
#[test]
fn fingerprinted_relation_refutations_replay_with_exact_keys() {
    let selected = FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed: FingerprintSeed::from_hex(&"42".repeat(32)).expect("valid seed"),
    };
    for (text, undefined) in [
        (
            "post Step using v on V::Vault::step { self.l = i or self.l = 1 - i }\n",
            false,
        ),
        (
            "post Step using v on V::Vault::step { self.l = i }\n",
            // The relation body, not the model postcondition, is undefined.
            true,
        ),
    ] {
        let relation_text = if undefined {
            "relation Div using v over (x: V::Vault::step, y: V::Vault::step) { 1 mod x.i >= y.i }"
        } else {
            DETERMINISTIC
        };
        let (package, relation, document) =
            package_and_relation(Vault::Custom(text), relation_text);
        let (packages, snapshots, initial) = initial_world(&document);
        let selected_subjects = subjects(&package, &packages, &snapshots, &initial);
        let outcome = check_model_relation(
            ModelRelationCheckRequest {
                fingerprint: Some(selected),
                spill_memory_ceiling_bytes: Some(1024),
                relation: &relation,
                package: &package,
                subjects: selected_subjects,
                limits: ModelCheckLimits::default(),
                max_depth: None,
                meter: UNLIMITED,
            },
            &Cancel::new(),
        )
        .expect("fingerprinted source relation request is admitted");
        let ModelRelationOutcome::Refuted { counterexample, .. } = outcome else {
            panic!("relation counterexample survives fingerprint retention: {outcome:?}");
        };
        if undefined {
            let fsl_replay::HyperCounterexampleKind::Undefined(undefined) = &counterexample.kind
            else {
                panic!("undefined result has exact-key evidence: {counterexample:?}");
            };
            assert_eq!(undefined.state_keys.len(), counterexample.traces.len());
            assert!(undefined
                .state_keys
                .iter()
                .all(|key| !key.as_bytes().is_empty()));
        }
        let replay_subjects = subjects(&package, &packages, &snapshots, &initial);
        let subject = replay_subjects.first().expect("one alias subject");
        let systems = [
            ModelSystem::new(subject.simulation.clone()).expect("model system"),
            ModelSystem::new(subject.simulation.clone()).expect("model system"),
        ];
        let replay = replay_model_relation_tuple(
            &ModelRelationReplay {
                relation: &relation,
                package: &package,
                systems: systems.iter().collect(),
                meter: UNLIMITED,
                cancel: &Cancel::new(),
            },
            &counterexample,
        )
        .expect("counterexample replays against exact model keys");
        match (undefined, replay) {
            (
                false,
                ModelTraceSettlement::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    ..
                },
            ) => {}
            (
                true,
                ModelTraceSettlement::Reproduced {
                    value: ModelTraceValue::HyperUndefined(_),
                    ..
                },
            ) => {}
            (_, other) => panic!("expected the corresponding replayed refutation, got {other:?}"),
        }
    }
}

/// FR-126-AC-34/35: the admitted evaluator input gets the same spill behavior,
/// fingerprint settlement, and typed storage refusal as the source wrapper.
#[trace("TC-3244", "FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
#[test]
fn admitted_relation_route_preserves_spill_fingerprint_and_storage_refusal() {
    let (package, checked_relation, document) = package_and_relation(Vault::Secure, DETERMINISTIC);
    let (packages, snapshots, initial) = initial_world(&document);
    let descriptor = ModelRelationDescriptor::of_source(&package, &checked_relation)
        .expect("checked relation has an admitted descriptor");
    let run = |fingerprint, spill_memory_ceiling_bytes| {
        let selected_subjects = subjects(&package, &packages, &snapshots, &initial);
        check_model_relation_input(
            ModelRelationInput {
                fingerprint,
                spill_memory_ceiling_bytes,
                relation: &descriptor,
                evaluator: &package,
                subjects: selected_subjects,
                limits: ModelCheckLimits::default(),
                max_depth: None,
                meter: UNLIMITED,
            },
            &Cancel::new(),
        )
        .expect("admitted relation request is accepted")
    };
    assert_eq!(run(None, Some(1024)), run(None, None));
    let selected = FingerprintOptions {
        bits: FingerprintBits::Bits128,
        seed: FingerprintSeed::from_hex(&"43".repeat(32)).expect("valid seed"),
    };
    let outcome = run(Some(selected), Some(1024));
    assert!(matches!(
        outcome,
        ModelRelationOutcome::FingerprintComplete {
            fingerprint_bits: 128,
            fingerprint_seed,
            fingerprint_key_inputs,
            ..
        } if fingerprint_seed == [0x43; 32] && fingerprint_key_inputs > 0
    ));

    inject_spill_failure_once("frontier", "write");
    let refusal = check_model_relation_input(
        ModelRelationInput {
            fingerprint: None,
            spill_memory_ceiling_bytes: Some(1024),
            relation: &descriptor,
            evaluator: &package,
            subjects: subjects(&package, &packages, &snapshots, &initial),
            limits: ModelCheckLimits::default(),
            max_depth: None,
            meter: UNLIMITED,
        },
        &Cancel::new(),
    )
    .expect_err("injected storage fault refuses a verdict");
    assert!(matches!(
        refusal,
        ModelRelationRefusal::Model(ModelCheckRefusal::SpillStorage(error))
            if error.store == "frontier" && error.operation == "write"
    ));
}

/// FR-126-AC-33: the admitted evaluator route retains exact-key refutations
/// under both fingerprint identity and spill-backed storage.
#[trace(
    "TC-3244",
    "FR-126-AC-33",
    "FR-126-AC-34",
    "FR-179-AC-2",
    "FR-179-AC-4"
)]
#[test]
fn admitted_fingerprinted_relation_refutation_replays_exactly() {
    let selected = FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed: FingerprintSeed::from_hex(&"44".repeat(32)).expect("valid seed"),
    };
    for undefined in [false, true] {
        let (vault, text) = if undefined {
            (
                Vault::Secure,
                "relation Div using v over (x: V::Vault::step, y: V::Vault::step) { 1 mod x.i >= y.i }",
            )
        } else {
            (
                Vault::Custom(
                    "post Step using v on V::Vault::step { self.l = i or self.l = 1 - i }\n",
                ),
                DETERMINISTIC,
            )
        };
        let (package, checked_relation, document) = package_and_relation(vault, text);
        let descriptor = ModelRelationDescriptor::of_source(&package, &checked_relation)
            .expect("checked relation has an admitted descriptor");
        let (packages, snapshots, initial) = initial_world(&document);
        let outcome = check_model_relation_input(
            ModelRelationInput {
                fingerprint: Some(selected),
                spill_memory_ceiling_bytes: Some(1024),
                relation: &descriptor,
                evaluator: &package,
                subjects: subjects(&package, &packages, &snapshots, &initial),
                limits: ModelCheckLimits::default(),
                max_depth: None,
                meter: UNLIMITED,
            },
            &Cancel::new(),
        )
        .expect("admitted relation request accepts both options");
        let ModelRelationOutcome::Refuted { counterexample, .. } = outcome else {
            panic!("admitted relation's exact refutation is retained: {outcome:?}");
        };
        if undefined {
            let fsl_replay::HyperCounterexampleKind::Undefined(found) = &counterexample.kind else {
                panic!("undefined tuple carries exact-key evidence: {counterexample:?}");
            };
            assert_eq!(found.state_keys.len(), counterexample.traces.len());
            assert!(found
                .state_keys
                .iter()
                .all(|key| !key.as_bytes().is_empty()));
        }
        let selected_subjects = subjects(&package, &packages, &snapshots, &initial);
        let subject = selected_subjects.first().expect("one relation alias");
        let systems = [
            ModelSystem::new(subject.simulation.clone()).expect("model system"),
            ModelSystem::new(subject.simulation.clone()).expect("model system"),
        ];
        let replay = replay_model_relation_tuple(
            &ModelRelationReplay {
                relation: &checked_relation,
                package: &package,
                systems: systems.iter().collect(),
                meter: UNLIMITED,
                cancel: &Cancel::new(),
            },
            &counterexample,
        )
        .expect("admitted-route counterexample replays with exact keys");
        match (&counterexample.kind, replay) {
            (
                fsl_replay::HyperCounterexampleKind::StepTuple,
                ModelTraceSettlement::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    ..
                },
            ) if !undefined => {}
            (
                fsl_replay::HyperCounterexampleKind::Undefined(_),
                ModelTraceSettlement::Reproduced {
                    value: ModelTraceValue::HyperUndefined(_),
                    ..
                },
            ) if undefined => {}
            (_, other) => panic!("expected the corresponding replayed refutation, got {other:?}"),
        }
    }
}

/// FR-179-AC-5: the first false tuple wins over later undefined tuples in
/// canonical transition order.
#[trace("TC-611", "FR-179-AC-5")]
#[test]
fn an_earlier_false_tuple_wins_over_later_undefined_tuples() {
    let relation = "relation Mod using v over (x: V::Vault::step, y: V::Vault::step) { 3 mod (2 - 2 * x.i) > y.i }";
    let (package, relation, document) = package_and_relation(Vault::Secure, relation);
    let (packages, snapshots, initial) = initial_world(&document);
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: subjects(&package, &packages, &snapshots, &initial),
            limits: ModelCheckLimits::default(),
            max_depth: None,
            meter: UNLIMITED,
        },
        &Cancel::new(),
    )
    .expect("the relation check is admitted");
    let ModelRelationOutcome::Refuted { counterexample, .. } = outcome else {
        panic!("the first false tuple refutes the relation: {outcome:?}");
    };
    assert_eq!(counterexample.kind, HyperCounterexampleKind::StepTuple);
    assert_eq!(counterexample.traces[0].steps.len(), 1);

    let subject_values = subjects(&package, &packages, &snapshots, &initial);
    let subject = subject_values.first().expect("one alias subject");
    let systems = [
        ModelSystem::new(subject.simulation.clone()).expect("a model system"),
        ModelSystem::new(subject.simulation.clone()).expect("a model system"),
    ];
    let replay = replay_model_relation_tuple(
        &ModelRelationReplay {
            relation: &relation,
            package: &package,
            systems: systems.iter().collect(),
            meter: UNLIMITED,
            cancel: &Cancel::new(),
        },
        &counterexample,
    )
    .expect("the false tuple replays");
    assert!(matches!(
        replay,
        ModelTraceSettlement::Reproduced {
            value: ModelTraceValue::Truth(false),
            ..
        }
    ));
}
