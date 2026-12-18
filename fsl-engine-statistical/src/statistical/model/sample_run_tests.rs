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
    let draw = |policy, workers, max_draws, work_units| {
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
                        emit: fsl_package::EmitLimits::fixture(),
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
            policy,
            None,
            Some(&mut |system, _| {
                consumed = system.fresh_meter().consumed(LimitKind::WorkUnits);
            }),
        )
        .expect("the run settles");
        (outcome, consumed)
    };
    let (calibrated, first_read) = draw(AccountingPolicy::V2, 1, 1, 1024);
    assert!(matches!(calibrated, StatisticalOutcome::Stopped {
        stop: StatisticalStop::Limit { .. }, partial, ..
    } if partial.samples == 1 && partial.draws == 1));
    assert!(first_read > 0);
    let (warm, cached_prefix) = draw(AccountingPolicy::V1, 1, 2, first_read);
    assert!(matches!(warm, StatisticalOutcome::Stopped {
        stop: StatisticalStop::Limit { .. }, partial, ..
    } if partial.samples == 2 && partial.draws == 2));
    assert_eq!(cached_prefix, first_read);

    let stop = |workers| {
        let (outcome, paid) = draw(AccountingPolicy::V2, workers, 2, first_read);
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
