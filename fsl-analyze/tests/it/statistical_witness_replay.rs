// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-193 "Replay" and "The qualitative claim" (TC-628, TC-640): a sampled
//! witness of `check_statistical` replays by re-running the sampler through
//! `replay_sampled_witness`, over the admitted subject and the claim's
//! reader, and converts to the ADR-018 counterexample it is.

use crate::route::TestRoot;
use crate::statistical_witness_support::{
    copy_provenance, copy_value, copy_witness, replay, sampler,
};
use filament_checked::model::probabilistic::ProbScheduler;
use filament_exact::{Cancel, CancelCause, StorageBox, Value};
use filament_semantic_value::catalog::{CatalogCode, UndefinedReason};
use fsl_analyze::statistical::{
    check_statistical, witness_reader, StatisticalRequest, DEFAULT_MAX_WITNESSES,
};
use fsl_eval::simulation::model::{ModelSystem, TransitionId};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::simulation::{sample_probabilistic, SampledDisagreement};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::statistical::{
    replay_sampled_witness, sampled_witness_counterexample, SampledParity, SampledWitness,
    SampledWitnessRefusal, SampledWitnessReplay, StatisticalLimits, StatisticalMethod,
    StatisticalOutcome, StatisticalVerdict, WitnessReplay, WitnessValue,
};
use fsl_replay::{CounterexampleKind, UndefinedLocus};
use fsl_replay_base::test_support::{
    fixture_add, fixture_bounds, fixture_integer_value, fixture_mul, fixture_rational,
    fixture_storage, FixtureCheckedCopy,
};
use ix_trace_rs::trace;

use crate::prob_world::{self, World};

/// `claim` of `world` decided with `method` at seed 7.
fn decide(
    world: &World,
    claim: &str,
    method: StatisticalMethod,
    max_witnesses: u32,
) -> StatisticalVerdict {
    let outcome = check_statistical(
        StatisticalRequest {
            workers: 1,
            audit_samples: None,
            subject: world.subject(),
            claim: world.claim(claim),
            method,
            seed: 7,
            sampler: sampler(),
            limits: StatisticalLimits::default(),
            max_witnesses,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the claim is decided");
    match outcome {
        StatisticalOutcome::Completed(verdict) => *verdict,
        other => panic!("expected a completed run, got {other:?}"),
    }
}

fn p95(name: &str, threshold: u32) -> String {
    format!(
        "probabilistic {name} using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         {{ quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= {threshold} }}\n"
    )
}

fn invalid_value() -> CatalogCode {
    CatalogCode::new("invalid_runtime_input", "invalid-value")
}

fn assert_replay(
    actual: Result<SampledWitnessReplay, SampledWitnessRefusal>,
    expected: SampledWitnessReplay,
) {
    let actual = actual.unwrap_or_else(|refusal| panic!("the witness replay refuses: {refusal:?}"));
    assert_eq!(actual, expected);
}

/// Checks FR-193-AC-2 (TC-628 step 2): each witness of the `2 ms` claim
/// replays `Reproduced`; with `d` changed to `2 ms` it refuses
/// `invalid_runtime_input`/`invalid-value`; under a seed whose draws differ
/// it settles `Inconclusive` on a draw; with its path probability changed it
/// settles `Inconclusive` on the path probability; and the verdict is the
/// same after each replay, so the item stays `measured`, rejected.
#[trace("TC-628", "FR-193-AC-2")]
#[test]
fn a_kept_witness_replays_and_each_alteration_is_caught() {
    let world = World::new(&prob_world::service(&p95("Two", 2)));
    let verdict = decide(&world, "Two", StatisticalMethod::Okamoto, 3);
    let before = format!("{verdict:?}");
    assert_eq!(verdict.witnesses.len(), 3);
    for witness in &verdict.witnesses {
        assert_replay(
            replay(&world, "Two", &verdict.provenance, witness),
            SampledWitnessReplay::Reproduced,
        );
    }

    let witness = &verdict.witnesses[0];
    let attempt = witness
        .steps
        .iter()
        .position(|step| step.random.len() == 2)
        .expect("the witness takes an attempt step");
    let mut outside = copy_witness(witness);
    let mut random = outside.steps[attempt]
        .random
        .iter()
        .map(|value| {
            value
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("a draw copies within fixture limits")
        })
        .collect::<Vec<_>>();
    random[0] = Value::Integer(fixture_integer_value(i128::from(2_i64)));
    outside.steps[attempt].random =
        StorageBox::admitted(random, fixture_bounds(), fixture_storage())
            .expect("bounded altered draws");
    let refusal = replay(&world, "Two", &verdict.provenance, &outside)
        .expect_err("2 ms is outside the support");
    assert_eq!(refusal.catalog_code(), Some(invalid_value()));

    // A seed under which the recomputed attempt step draws `d = 1 ms`, where
    // the record has another `d`.
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let claim = world.claim("Two");
    let ProbScheduler::Workload(name) = claim.scheduler() else {
        panic!("a workload claim");
    };
    let evaluator_model = world.package.checked().probabilistic_model();
    let workload = evaluator_model
        .workload(name)
        .expect("the workload is declared");
    let start = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let is_one = |value: Option<&Value>| matches!(value, Some(Value::Integer(integer)) if *integer == fixture_integer_value(i128::from(1_i64)));
    let found = (8_u64..).take(512).find_map(|seed| {
        let mut provenance = copy_provenance(&verdict.provenance);
        provenance.seed = seed;
        let replayed = replay(&world, "Two", &provenance, witness)
            .expect("the replay remains admitted while searching for a draw mismatch");
        let SampledWitnessReplay::Inconclusive(SampledParity::Draw(SampledDisagreement::Draw {
            step,
            ..
        })) = replayed
        else {
            return None;
        };
        let at = usize::try_from(step).ok()?;
        let recorded = witness.steps.get(at)?;
        let other = sample_probabilistic(
            &system,
            workload,
            &start,
            &sampler(),
            seed,
            witness.trace,
            u64::try_from(witness.steps.len()).ok()?.saturating_add(1),
            &mut TestRoot::new().exec(),
        )
        .expect("the recomputed sample remains admitted while searching for a seed");
        let drawn = other.steps.get(at)?;
        (recorded.random.len() == 2
            && is_one(drawn.random.first())
            && !is_one(recorded.random.first()))
        .then_some(seed)
    });
    assert!(
        found.is_some(),
        "some seed recomputes d = 1 ms at an attempt"
    );

    let mut doubled = copy_witness(witness);
    doubled.path_probability = fixture_add(&witness.path_probability, &witness.path_probability);
    assert_replay(
        replay(&world, "Two", &verdict.provenance, &doubled),
        SampledWitnessReplay::Inconclusive(SampledParity::Draw(
            SampledDisagreement::PathProbability {
                recomputed: StorageBox::admitted(
                    witness.path_probability.fixture_copy(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("bounded recomputed probability"),
            },
        )),
    );
    assert_eq!(
        format!("{verdict:?}"),
        before,
        "a replay leaves the verdict unchanged"
    );
}

/// Checks FR-193-AC-2's value clause: a witness whose recorded value is not
/// the one the claim reads on the recomputed sample, and one cut short of
/// its steps, settle `Inconclusive` though every recorded draw is right.
#[trace("TC-628", "FR-193-AC-2")]
#[test]
fn a_witness_with_another_value_or_length_is_inconclusive() {
    let world = World::new(&prob_world::service(&p95("Two", 2)));
    let verdict = decide(&world, "Two", StatisticalMethod::Okamoto, 1);
    let witness = &verdict.witnesses[0];

    let mut other = copy_witness(witness);
    other.value = WitnessValue::Event(true);
    let Ok(SampledWitnessReplay::Inconclusive(SampledParity::Value { recorded, replayed })) =
        replay(&world, "Two", &verdict.provenance, &other)
    else {
        panic!("another value disagrees");
    };
    assert_eq!(*recorded, WitnessValue::Event(true));
    assert_eq!(replayed.as_deref(), Some(&witness.value));

    let mut short = copy_witness(witness);
    short.steps.pop();
    short.path_probability = short
        .steps
        .iter()
        .fold(fixture_rational(1, 1), |product, step| {
            fixture_mul(&product, &step.probability)
        });
    // The claim is read on the replayed record, not on a regenerated sample:
    // the reading needs the step the short record lacks.
    assert_replay(
        replay(&world, "Two", &verdict.provenance, &short),
        SampledWitnessReplay::Inconclusive(SampledParity::Draw(SampledDisagreement::End)),
    );
}

/// Checks FR-193-AC-4 (TC-640 step 3): FR-189-AC-6's undefined sample is
/// kept as a witness with value `Undefined(UndefinedEvaluation)` and replays
/// `Reproduced`; with its cause changed to `precondition-false` it settles
/// `Inconclusive`.
#[trace("TC-640", "FR-193-AC-4")]
#[test]
fn an_undefined_witness_replays_and_a_changed_cause_is_inconclusive() {
    let claim = "probabilistic Kept using ev on M over (c: M::Coin) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    let world = World::new(&prob_world::coin(claim));
    let verdict = decide(
        &world,
        "Kept",
        StatisticalMethod::Okamoto,
        DEFAULT_MAX_WITNESSES,
    );
    let witness = verdict.witnesses.first().expect("the undefined witness");
    let WitnessValue::Undefined(evaluation) = &witness.value else {
        panic!("an undefined witness: {:?}", witness.value);
    };
    assert_replay(
        replay(&world, "Kept", &verdict.provenance, witness),
        SampledWitnessReplay::Reproduced,
    );

    let mut changed = copy_witness(witness);
    let mut evaluation = evaluation
        .copy_within(fixture_bounds(), fixture_storage())
        .expect("bounded undefined evaluation");
    let UndefinedCause::Family(record) = &mut evaluation.cause else {
        panic!("a family cause: {:?}", evaluation.cause);
    };
    // By hand: the claim reads the coin a `drop` with `b = 0` deleted.
    assert_eq!(record.reason, UndefinedReason::AbsentKey);
    record.reason = UndefinedReason::PreconditionFalse;
    changed.value = WitnessValue::Undefined(evaluation);
    assert_replay(
        replay(&world, "Kept", &verdict.provenance, &changed),
        SampledWitnessReplay::Inconclusive(SampledParity::Value {
            recorded: Box::new(copy_value(&changed.value)),
            replayed: Some(Box::new(copy_value(&witness.value))),
        }),
    );
}

/// Checks FR-193 "The qualitative claim" (FR-193-AC-3's conversion): a
/// witness of ADR-024 §7.1's fault claim, one with a fault, converts to the
/// counterexample of its subject: the initial state and binding its test
/// records and its steps and post-state keys; an undefined witness
/// converts to the undefined-evaluation counterexample of its evaluation.
#[trace("TC-628", "FR-193-AC-3")]
#[test]
fn a_witness_is_the_counterexample_of_the_qualitative_claim() {
    let claim = "probabilistic Fault using ev on M over (n: M::Node) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.005 \
         { probability <= 0.01 [ eventually[0,1000] holds(not n.healthy) ] }";
    let world = World::new(&prob_world::health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 99",
        false,
        claim,
    ));
    let verdict = decide(&world, "Fault", StatisticalMethod::Sprt, 1);
    assert_eq!(verdict.witnesses.len(), 1);
    let witness = &verdict.witnesses[0];
    assert_eq!(witness.value, WitnessValue::Event(true));
    let counterexample = sampled_witness_counterexample(
        witness,
        &verdict.provenance,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the provenance places the witness");
    let test = &verdict.provenance.tests[0];
    assert_eq!(counterexample.initial_state, 0);
    assert_eq!(counterexample.over_binding, test.binding);
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    assert_eq!(counterexample.lasso, None);
    assert_eq!(counterexample.prefix.len(), witness.steps.len());
    for (step, taken) in counterexample.prefix.iter().zip(&witness.steps) {
        let TransitionId::Operation(transition) = &taken.transition else {
            panic!("an operation step");
        };
        assert_eq!(&step.transition, transition);
        assert_eq!(step.post_state, taken.post_state);
    }

    let unknown = SampledWitness {
        test: 9,
        ..copy_witness(witness)
    };
    assert!(matches!(
        sampled_witness_counterexample(
            &unknown,
            &verdict.provenance,
            fixture_bounds(),
            fixture_storage()
        ),
        Err(SampledWitnessRefusal::UnknownTest { test: 9 })
    ));

    let coin = "probabilistic Kept using ev on M over (c: M::Coin) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    let world = World::new(&prob_world::coin(coin));
    let coin_verdict = decide(&world, "Kept", StatisticalMethod::Okamoto, 0);
    let undefined = coin_verdict
        .witnesses
        .first()
        .expect("the undefined witness");
    let counterexample = sampled_witness_counterexample(
        undefined,
        &coin_verdict.provenance,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the provenance places the witness");
    let WitnessValue::Undefined(evaluation) = &undefined.value else {
        panic!("undefined");
    };
    assert_eq!(
        counterexample.kind,
        CounterexampleKind::UndefinedEvaluation(
            evaluation
                .copy_within(fixture_bounds(), fixture_storage())
                .expect("bounded undefined evaluation")
        )
    );
    assert!(matches!(evaluation.site.locus, UndefinedLocus::Atom(_)));
}

/// Checks FR-193-AC-4's replay clause for a long-run fraction, whose only
/// witness is an undefined one: over `Coin`, the regenerative walk reads the
/// coin after a `drop` with `b = 0` deleted it (`absent-key`), keeps that
/// walk as an undefined witness, and the witness replays `Reproduced` by
/// walking again to its position.
#[trace("TC-640", "FR-193-AC-4")]
#[test]
fn a_long_run_undefined_witness_replays() {
    let claim = "probabilistic Stays using ev on M over (c: M::Coin) under Even on origin \
         with alpha 0.1, beta 0.1, indifference 0.1 \
         { long_run_fraction holds(c.v = 0) >= 0.3 }";
    let world = World::new(&prob_world::coin(claim));
    let verdict = decide(
        &world,
        "Stays",
        StatisticalMethod::Regenerative { min_cycles: 10 },
        DEFAULT_MAX_WITNESSES,
    );
    let [witness] = &verdict.witnesses[..] else {
        panic!("one undefined witness: {:?}", verdict.witnesses);
    };
    assert!(matches!(witness.value, WitnessValue::Undefined(_)));
    assert_replay(
        replay(&world, "Stays", &verdict.provenance, witness),
        SampledWitnessReplay::Reproduced,
    );
}

/// FR-193 "Replay": a witness whose test the provenance does not record, or
/// whose test starts at an initial state the subject lacks, is refused
/// `invalid_runtime_input`/`invalid-value`, not settled.
#[trace("TC-628", "FR-193-AC-2")]
#[test]
fn a_witness_the_subject_does_not_place_is_refused_with_a_catalog_code() {
    let world = World::new(&prob_world::service(&p95("Two", 2)));
    let verdict = decide(&world, "Two", StatisticalMethod::Okamoto, 1);
    let witness = &verdict.witnesses[0];

    let stray = SampledWitness {
        test: 9,
        ..copy_witness(witness)
    };
    let refusal = replay(&world, "Two", &verdict.provenance, &stray).expect_err("no test 9");
    assert!(matches!(
        refusal,
        SampledWitnessRefusal::UnknownTest { test: 9 }
    ));
    assert_eq!(refusal.catalog_code(), Some(invalid_value()));

    let mut provenance = copy_provenance(&verdict.provenance);
    provenance.tests[0].initial = 5;
    let refusal = replay(&world, "Two", &provenance, witness).expect_err("no initial state 5");
    assert!(matches!(
        refusal,
        SampledWitnessRefusal::UnknownInitial { initial: 5, .. }
    ));
    assert_eq!(refusal.catalog_code(), Some(invalid_value()));
}

/// Checks FR-193-AC-3's first clause: a `Measure` witness of the `2 ms`
/// claim converts to the counterexample of the qualitative claim, with its
/// steps and post-state keys, as a formula refutation. (Its FR-128 settlement
/// is STD-250's.)
#[trace("TC-628", "FR-193-AC-3")]
#[test]
fn a_measure_witness_converts_to_a_formula_counterexample() {
    let world = World::new(&prob_world::service(&p95("Two", 2)));
    let verdict = decide(&world, "Two", StatisticalMethod::Okamoto, 1);
    let witness = &verdict.witnesses[0];
    assert!(matches!(witness.value, WitnessValue::Measure(_)));
    let counterexample = sampled_witness_counterexample(
        witness,
        &verdict.provenance,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the provenance places the witness");
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    assert_eq!(counterexample.prefix.len(), witness.steps.len());
    for (step, taken) in counterexample.prefix.iter().zip(&witness.steps) {
        let TransitionId::Operation(transition) = &taken.transition else {
            panic!("an operation step");
        };
        assert_eq!(&step.transition, transition);
        assert_eq!(step.post_state, taken.post_state);
    }
}

/// FR-193 "Replay": a replay the caller cancels is refused
/// `cancelled`/`caller-cancelled`, not reported as a broken invariant.
#[trace("TC-628", "FR-193-AC-2")]
#[test]
fn a_cancelled_replay_is_refused_as_cancelled() {
    let world = World::new(&prob_world::service(&p95("Two", 2)));
    let verdict = decide(&world, "Two", StatisticalMethod::Okamoto, 1);
    let root = TestRoot::new();
    let system =
        ModelSystem::new(world.subject().simulation, &mut root.exec()).expect("the subject admits");
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let checked = world.claim("Two");
    let ProbScheduler::Workload(name) = &checked.scheduler() else {
        panic!("a workload claim");
    };
    let evaluator_model = world.package.checked().probabilistic_model();
    let workload = evaluator_model
        .workload(name)
        .expect("the workload is declared");
    let mut reader = witness_reader(&system, &world.package, checked, &sampler(), root.exec())
        .expect("the claim is read");
    let refusal = replay_sampled_witness(
        &WitnessReplay {
            system: &system,
            timed: None,
            workload,
            provenance: &verdict.provenance,
        },
        &verdict.witnesses[0],
        &mut reader,
        &mut TestRoot::with_cancel(&cancel).exec(),
    )
    .expect_err("a cancelled replay is refused");
    assert_eq!(
        refusal.catalog_code(),
        Some(CatalogCode::new("cancelled", "caller-cancelled"))
    );
}

/// Checks TC-628 step 4 and FR-193-AC-5: supplement `Service` and `Health`
/// with the independent `test/mixed-workload` selection and `Both` workload.
/// S4 emits the mixed workload while the `2 ms` and fault-claim witnesses
/// still replay `Reproduced` over the checked stochastic subjects.
#[trace("TC-628", "FR-193-AC-5")]
#[test]
fn witnesses_replay_when_the_package_also_emits_a_mixed_workload() {
    let service = World::with_mixed_workload(&prob_world::service(&p95("Two", 2)));
    fsl_package::emit(
        &service.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the package with Both emits");
    let verdict = decide(&service, "Two", StatisticalMethod::Okamoto, 3);
    assert_eq!(verdict.witnesses.len(), 3);
    for witness in &verdict.witnesses {
        assert_replay(
            replay(&service, "Two", &verdict.provenance, witness),
            SampledWitnessReplay::Reproduced,
        );
    }

    let claim = "probabilistic Fault using ev on M over (n: M::Node) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.005 \
         { probability <= 0.01 [ eventually[0,1000] holds(not n.healthy) ] }";
    let health = World::with_mixed_workload(&prob_world::health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 99",
        false,
        claim,
    ));
    fsl_package::emit(
        &health.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the package with Both emits");
    let verdict = decide(&health, "Fault", StatisticalMethod::Sprt, 1);
    assert_eq!(verdict.witnesses.len(), 1);
    assert_replay(
        replay(&health, "Fault", &verdict.provenance, &verdict.witnesses[0]),
        SampledWitnessReplay::Reproduced,
    );

    let ordinary_service = World::new(&prob_world::service(&p95("Two", 2)));
    fsl_package::emit(
        &ordinary_service.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("ordinary Service remains emittable");
}

/// TC-761 step 4 and FR-280-AC-5: `Service`'s checked unit, supplemented with
/// the emitted `Both` workload, is served by EN-4's entry. The `2 ms` claim
/// (Okamoto, seed 7, `max_witnesses` 3) settles one `measured`, rejected record
/// naming EN-4 whose three witnesses each replay `Reproduced`; repeated runs
/// return the same record.
#[trace("TC-761")]
#[test]
fn the_provider_entry_serves_a_package_with_a_mixed_workload() {
    use fsl_analyze::statistical::manifest::BACKEND_ID;
    use fsl_analyze::statistical::provider::{serve_items, RoutedItem};
    use fsl_foundation::RequestIndex;
    use fsl_replay::TerminalValue;

    let world = World::with_mixed_workload(&prob_world::service(&p95("Two", 2)));
    let before = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the supplemented unit emits");

    let serve = || {
        let mut records = serve_items(
            vec![RoutedItem {
                index: RequestIndex::new(0),
                request: StatisticalRequest {
                    workers: 1,
                    audit_samples: None,
                    subject: world.subject(),
                    claim: world.claim("Two"),
                    method: StatisticalMethod::Okamoto,
                    seed: 7,
                    sampler: sampler(),
                    limits: StatisticalLimits::default(),
                    max_witnesses: 3,
                    symmetry: Vec::new(),
                    timed_sampling: fsl_replay::statistical::TimedSampling::default(),
                },
            }],
            &mut TestRoot::new().exec(),
        );
        assert_eq!(records.len(), 1);
        records.remove(0).expect("the item settles a record")
    };
    let record = serve();
    assert_eq!(record.request_index(), RequestIndex::new(0));
    assert_eq!(record.backend().map(|id| id.as_str()), Some(BACKEND_ID));
    let TerminalValue::Measured(verdict) = record.value().native_value() else {
        panic!("expected measured, got {:?}", record.value());
    };
    assert_eq!(
        verdict.decision,
        fsl_replay::statistical::Decision::Rejected
    );
    assert_eq!(verdict.witnesses.len(), 3);
    for witness in &verdict.witnesses {
        assert_replay(
            replay(&world, "Two", &verdict.provenance, witness),
            SampledWitnessReplay::Reproduced,
        );
    }
    let replayed_record = serve();
    assert_eq!(replayed_record.request_index(), record.request_index());
    assert_eq!(replayed_record.backend(), record.backend());
    match (
        replayed_record.value().native_value(),
        record.value().native_value(),
    ) {
        (TerminalValue::Measured(actual), TerminalValue::Measured(expected)) => {
            assert_eq!(actual, expected)
        }
        _ => panic!("replay preserves the measured terminal value"),
    }
    let after = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the supplemented unit still emits");
    assert_eq!(before.package().bytes(), after.package().bytes());
}

/// The item at `index` deciding `P95` (threshold 2) with `method` under
/// `limits`.
fn routed<'a>(
    world: &'a World,
    index: usize,
    method: StatisticalMethod,
    limits: StatisticalLimits,
) -> fsl_analyze::statistical::provider::RoutedItem<'a> {
    fsl_analyze::statistical::provider::RoutedItem {
        index: fsl_foundation::RequestIndex::new(index),
        request: StatisticalRequest {
            workers: 1,
            audit_samples: None,
            subject: world.subject(),
            claim: world.claim("Two"),
            method,
            seed: 7,
            sampler: sampler(),
            limits,
            max_witnesses: 1,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
    }
}

/// TC-761 step 2 for the entry's item handling: each item keeps its own
/// request index and its place in the result, whether it settles `measured`,
/// stops at a limit, or is a negotiation refusal that settles no record.
#[trace("TC-761")]
#[test]
fn the_provider_entry_keeps_each_items_index_and_settlement() {
    use fsl_analyze::statistical::provider::serve_items;
    use fsl_foundation::RequestIndex;
    use fsl_replay::settle::UnsettledRefusal;
    use fsl_replay::statistical::StatisticalLimit;
    use fsl_replay::{IncompleteCause, TerminalValue};

    let world = World::new(&prob_world::service(&p95("Two", 2)));
    let tiny = StatisticalLimits {
        max_samples: 10,
        ..StatisticalLimits::default()
    };
    let results = serve_items(
        vec![
            routed(&world, 7, StatisticalMethod::Okamoto, tiny),
            routed(
                &world,
                3,
                StatisticalMethod::Regenerative { min_cycles: 2 },
                StatisticalLimits::default(),
            ),
            routed(
                &world,
                5,
                StatisticalMethod::Okamoto,
                StatisticalLimits::default(),
            ),
        ],
        &mut TestRoot::new().exec(),
    );
    assert_eq!(results.len(), 3);
    let limited = results[0].as_ref().expect("a limit stop settles a record");
    assert_eq!(limited.request_index(), RequestIndex::new(7));
    assert!(matches!(
        limited.value().native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(StatisticalLimit::MaxSamples.setting())
                && stop.bound == Some(10)
    ));
    assert!(matches!(
        results[1],
        Err(UnsettledRefusal::NotStatistical(_))
    ));
    let measured = results[2].as_ref().expect("the third item settles");
    assert_eq!(measured.request_index(), RequestIndex::new(5));
    assert!(matches!(
        measured.value().native_value(),
        TerminalValue::Measured(_)
    ));
}

/// A cancelled handle settles each item incomplete with its cancellation stop,
/// in its request-order result slot.
#[trace("TC-761")]
#[test]
fn a_cancelled_run_propagates_each_item_stop_in_order() {
    use fsl_analyze::statistical::provider::serve_items;
    use fsl_foundation::RequestIndex;
    use fsl_replay::{IncompleteCause, TerminalValue};

    let world = World::new(&prob_world::service(&p95("Two", 2)));
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let results = serve_items(
        vec![
            routed(
                &world,
                4,
                StatisticalMethod::Okamoto,
                StatisticalLimits::default(),
            ),
            routed(
                &world,
                2,
                StatisticalMethod::Sprt,
                StatisticalLimits::default(),
            ),
        ],
        &mut TestRoot::with_cancel(&cancel).exec(),
    );
    assert_eq!(results.len(), 2, "one result slot per input item");
    for (result, index) in results.iter().zip([4, 2]) {
        let Ok(record) = result else {
            panic!("a cancellation settles its item: {result:?}");
        };
        assert_eq!(record.request_index(), RequestIndex::new(index));
        assert!(
            matches!(
                record.value().native_value(),
                TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                    if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
            ),
            "the request cancellation remains explicit: {record:?}"
        );
    }
}
