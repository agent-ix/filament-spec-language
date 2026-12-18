// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_exact::LimitKind;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, PopulationUniverse, SubjectRunLimits,
};
use fsl_eval::simulation::ExpansionLimit;
use fsl_foundation::SourceIdentity;
use fsl_replay_base::statistical::vocabulary::StatisticalStop;
use fsl_replay_spine::spine::{self, DependencyInput, ParseRequest, SpineLimits};
use fsl_semantics::model::observation::document_reference;
use fsl_semantics::source::ClaimRef;
use ix_trace_rs::trace;

#[trace("FR-191-AC-8", "FR-120-AC-35")]
#[test]
fn repeated_model_predicate_stops_at_the_same_visit_with_parallel_workers() {
    const SOURCE: &str =
        include_str!("../../../../tools/fsl-probability-check/tests/fixtures/coin.native");
    const MODEL: &[u8] = include_bytes!(
        "../../../../tools/fsl-probability-check/tests/fixtures/coin.semantic-ir.json"
    );
    const SNAPSHOT: &[u8] =
        include_bytes!("../../../../tools/fsl-probability-check/tests/fixtures/coin.snapshot.json");
    let bounded = SOURCE.replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    );
    let source = format!(
        "{bounded}\nprobabilistic CoinRead using inf on M over (c: M::Coin) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         {{ probability >= 0.5 [ eventually[0,1] holds(not c.heads) ] }}\n"
    );
    let packages = fsl_model_intake::package_input([MODEL]).expect("the coin model");
    let stages = SpineLimits::default();
    let cancel = Cancel::new();
    let identity = SourceIdentity::new("test", "en4-memo");
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "en4-memo.native",
            bytes: source.as_bytes(),
        },
        stages.source,
        &cancel,
    )
    .expect("the source parses")
    .into_value();
    let models = spine::select(&parsed, &packages, stages.model, &cancel)
        .expect("the model selection admits")
        .into_value();
    let checked = spine::check::<fsl_package::UseEmissionBudget>(
        &parsed,
        spine::UnitCheckOptions::new(
            "en4-memo".to_owned(),
            &models,
            &DependencyInput::default(),
            stages,
            &cancel,
        ),
    )
    .expect("the statistical claim checks")
    .into_value();
    let package = checked.package();
    let graph = package.checker_record();
    let claim = ClaimRef::new(
        &graph.checked().probabilistic_model().claims()[0],
        &graph.probabilistic_facts().claims()[0],
    );
    let initial = document_reference(SNAPSHOT).expect("the coin snapshot reference");
    let snapshots = BTreeMap::from([(initial.clone(), SNAPSHOT.to_vec())]);
    let sampler =
        DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("the sampler");
    let draw = |workers, max_draws, work_units| {
        let request = StatisticalRequest {
            subject: ModelSubject {
                simulation: ModelSimulationRequest {
                    input: ModelCheckInput::source(package),
                    packages: &packages,
                    snapshots: &snapshots,
                    initial: vec![initial.clone()],
                    universes: vec![PopulationUniverse {
                        population: filament_checked::key::DeclarationKey {
                            package: "test/coin-atom".to_owned(),
                            node: "ix://test/coin-atom/coins".to_owned(),
                        },
                        keys: vec!["c".to_owned()],
                    }],
                    limits: SubjectRunLimits {
                        normalization: Default::default(),
                        observation: Default::default(),
                        expansion: ExpansionLimits { max_candidates: 64 },
                        meter: spine::default_accounting(work_units),
                        emit: stages.package.emit(),
                    },
                },
                proof_bounds: Vec::new(),
            },
            claim,
            method: StatisticalMethod::Sprt,
            seed: 17,
            workers,
            sampler: sampler.clone(),
            limits: StatisticalLimits {
                max_draws,
                ..StatisticalLimits::default()
            },
            max_witnesses: 0,
            symmetry: Vec::new(),
            timed_sampling: TimedSampling::default(),
        };
        let mut consumed = 0;
        let outcome = check_statistical_inner(
            request,
            &cancel,
            None,
            Some(&mut |system, _| {
                consumed = system.fresh_meter().consumed(LimitKind::WorkUnits);
            }),
        )
        .expect("the run settles");
        (outcome, consumed)
    };
    let (calibrated, first_read) = draw(1, 1, 1024);
    assert!(matches!(calibrated, StatisticalOutcome::Stopped {
        stop: StatisticalStop::Limit { .. }, partial, ..
    } if partial.samples == 1 && partial.draws == 1));
    assert!(first_read > 0);

    let stop = |workers| {
        let (outcome, paid) = draw(workers, 2, first_read);
        let StatisticalOutcome::Stopped {
            stop: StatisticalStop::Expansion(stop),
            partial,
            provenance,
        } = outcome
        else {
            panic!("the repeated predicate must stop: {outcome:?}")
        };
        assert_eq!(
            stop.limit,
            Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))
        );
        assert_eq!(partial.samples, 1);
        assert_eq!(partial.draws, 2);
        assert_eq!(paid, first_read);
        assert_eq!(provenance.seed, 17);
        provenance
    };
    assert_eq!(stop(1), stop(2));
}

/// FR-191-AC-8: a disconnected sender for the second binding reports its
/// failed trace only after an earlier receipt in that batch has settled.
#[trace("FR-191-AC-8", "FR-192-AC-8")]
#[test]
fn failed_send_on_later_binding_preserves_lower_receipt_work() {
    use std::sync::mpsc;

    let mut limits = fsl_replay_base::limits::AccountingLimits::default().0;
    limits.work_units = 10;
    let scope = filament_exact::WorkScope::new(limits);
    let (worker_sender, worker_receiver) = mpsc::sync_channel(1);
    let (disconnected_sender, disconnected_receiver) = mpsc::sync_channel(1);
    drop(disconnected_receiver);
    let (result_sender, first_result) = mpsc::channel();
    let (unused_result_sender, second_result) = mpsc::channel();
    drop(unused_result_sender);
    let pool = WorkerPool {
        senders: vec![worker_sender, disconnected_sender],
        results: vec![first_result, second_result],
    };

    let worker_scope = scope.clone();
    let worker = std::thread::spawn(move || {
        for _ in 0..2 {
            let WorkerCommand::Sample {
                index,
                trace,
                admission,
                ..
            } = worker_receiver.recv().expect("worker remains connected");
            let turn = admission.try_enter().expect("lower receipt is admitted");
            worker_scope
                .meter()
                .charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::ModelCandidate)
                        .work(filament_exact::Integer::from(1_u64)),
                )
                .expect("receipt work is within the shared budget");
            drop(turn);
            let (acknowledge, acknowledged) = mpsc::channel();
            result_sender
                .send(WorkerResponse {
                    index,
                    trace,
                    result: Ok(Drawn {
                        sample: Sample::Event(true),
                        steps: Vec::new(),
                        end: None,
                    }),
                    acknowledge,
                })
                .expect("the batch is collecting this receipt");
            acknowledged
                .recv()
                .expect("the batch releases the settled receipt");
        }
    });

    let population = filament_checked::key::DeclarationKey {
        package: "test/statistical-send".to_owned(),
        node: "ix://test/statistical-send/objects".to_owned(),
    };
    let first_binding = TestSubject {
        initial: 0,
        binding: Some(ModelInstance {
            population: population.clone(),
            key: "a".to_owned(),
        }),
        reference: None,
    };
    let later_binding = TestSubject {
        initial: 0,
        binding: Some(ModelInstance {
            population,
            key: "b".to_owned(),
        }),
        reference: None,
    };
    let mut received = Vec::new();
    let first_batch = scope.ordered_batch(1);
    assert!(sample_worker_chunk(
        &pool,
        &first_batch,
        &first_binding,
        7,
        0,
        &[0],
        &mut |trace, result| {
            assert!(result.is_ok());
            received.push(trace);
            true
        },
    ));
    assert_eq!(scope.consumed_work(), 1);

    // The odd traces are the next binding's stream. Its worker 1 sender is
    // disconnected, so trace 3 fails after worker 0 settles trace 1.
    let later_batch = scope.ordered_batch(2);
    assert!(!sample_worker_chunk(
        &pool,
        &later_batch,
        &later_binding,
        7,
        0,
        &[1, 3],
        &mut |trace, result| {
            received.push(trace);
            if trace == 1 {
                assert!(result.is_ok());
                assert_eq!(scope.consumed_work(), 2);
            } else {
                assert_eq!(trace, 3);
                assert!(result.is_err());
                assert_eq!(scope.consumed_work(), 2);
            }
            true
        },
    ));
    assert_eq!(received, [0, 1, 3]);
    assert_eq!(scope.consumed_work(), 2);
    drop(pool);
    worker.join().expect("the controlled worker exits cleanly");
}
