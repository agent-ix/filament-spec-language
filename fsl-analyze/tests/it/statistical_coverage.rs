// SPDX-License-Identifier: AGPL-3.0-or-later
//! Statistical interval coverage and replay over models with known exact
//! probabilities (ADR-024 ST-4, ST-5, ST-7; FR-189-AC-16, FR-193).

use filament_exact::Rational;
use filament_semantic_value::selection::DefinitionRef;
use fsl_analyze::statistical::{check_statistical, StatisticalRequest, DEFAULT_MAX_WITNESSES};
use fsl_replay::statistical::{
    StatisticalLimits, StatisticalMethod, StatisticalOutcome, StatisticalVerdict,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use crate::prob_world::{self, World};

const CLAIM: &str = "probabilistic CoinGone using ev on M over (c: M::Coin) under Even on origin \
    with alpha 0.05, beta 0.05, indifference 0.2 \
    { probability >= 0.5 [ eventually[1,1] holds(c.v = 1) ] }";

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn weighted_coin_probability(success_weight: i64, failure_weight: i64) -> Rational {
    ratio(
        success_weight,
        success_weight
            .checked_add(failure_weight)
            .expect("test weights fit in i64"),
    )
}

fn sampler() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
        .expect("a valid sampler reference")
}

fn world_with_weights(claim: &str, success_weight: i64, failure_weight: i64) -> World {
    World::new(&prob_world::Model {
        package: "test/cpcoin",
        object: "Coin",
        population: "coins",
        key: "c",
        integers: vec![("Bit", 0, 1)],
        fields: vec![("v", "ix://test/cpcoin/Bit".to_owned())],
        operations: vec![prob_world::Operation {
            name: "flip",
            parameters: vec![("b", "ix://test/cpcoin/Bit".to_owned())],
            modifies: vec!["v"],
            deletes: false,
        }],
        body: format!(
            "bound B on M::coins [1]\n\
             post Flipped using v on M::Coin::flip {{ self.v = b }}\n\
             random Coin::flip(b) ~ {{ 0: {failure_weight}, 1: {success_weight} }};\n\
             workload Even on M {{ weight Coin::flip = 1; }}\n{claim}"
        ),
        initial: serde_json::json!({"v": {"integer": "0"}}),
    })
}

fn world(claim: &str) -> World {
    world_with_weights(claim, 1, 1)
}

fn decide(world: &World, seed: u64, workers: usize) -> StatisticalVerdict {
    let outcome = check_statistical(
        StatisticalRequest {
            workers,
            subject: world.subject(),
            claim: world.claim("CoinGone"),
            method: StatisticalMethod::ClopperPearson,
            seed,
            sampler: sampler(),
            limits: StatisticalLimits::default(),
            max_witnesses: DEFAULT_MAX_WITNESSES,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the sampled claim is accepted by EN-4");
    match outcome {
        StatisticalOutcome::Completed(verdict) => *verdict,
        other => panic!("expected a completed statistical run, got {other:?}"),
    }
}

fn completed_decision(world: &World, seed: u64, method: StatisticalMethod) -> StatisticalVerdict {
    let outcome = check_statistical(
        StatisticalRequest {
            workers: 1,
            subject: world.subject(),
            claim: world.claim("CoinGone"),
            method,
            seed,
            sampler: sampler(),
            limits: StatisticalLimits::default(),
            max_witnesses: DEFAULT_MAX_WITNESSES,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the sampled claim is accepted by EN-4");
    match outcome {
        StatisticalOutcome::Completed(verdict) => *verdict,
        other => panic!("expected a completed statistical run, got {other:?}"),
    }
}

/// Over 1,024 deterministic seeds, the exact interval contains the model's
/// known stochastic probability `1/2` at least 90% of the time.
#[trace("TC-624")]
#[test]
fn clopper_pearson_coverage() {
    let world = world(CLAIM);
    let true_probability = ratio(1, 2);
    assert_eq!(decide(&world, 7, 1), decide(&world, 7, 1));
    let mut covered = 0_u64;

    for seed in 0..1_024 {
        let verdict = decide(&world, seed, 1);
        assert_eq!(verdict.basis.method, StatisticalMethod::ClopperPearson);
        assert_eq!(verdict.basis.samples, 38);
        let (lower, upper) = verdict.tests[0]
            .interval
            .as_ref()
            .expect("Clopper–Pearson reports an interval");
        if !fixture_less(&true_probability, lower) && !fixture_less(upper, &true_probability) {
            covered += 1;
        }
    }

    assert!(
        covered * 100 >= 90 * 1_024,
        "coverage was {covered}/1024 for the true probability 1/2"
    );
}

/// FR-193-AC-2: a Clopper–Pearson witness replays against the same model and
/// provenance, reproducing the sampled path.
#[trace("TC-628", "FR-193-AC-2")]
#[test]
fn clopper_pearson_witness_replays() {
    let world = world(CLAIM);
    let verdict = decide(&world, 7, 1);
    assert_eq!(verdict.basis.method, StatisticalMethod::ClopperPearson);
    assert!(!verdict.witnesses.is_empty(), "the sample has a witness");
    for witness in &verdict.witnesses {
        assert!(matches!(
            crate::statistical_witness_support::replay(
                &world,
                "CoinGone",
                &verdict.provenance,
                witness,
            ),
            Ok(fsl_replay::statistical::SampledWitnessReplay::Reproduced)
        ));
    }
}

#[trace("FR-1097-AC-12")]
#[test]
fn weighted_statistical_witnesses_preserve_order_and_exact_probability() {
    let model = world_with_weights(CLAIM, 4, 1);
    let serial = decide(&model, 7, 1);
    assert_eq!(serial, decide(&model, 7, 4));
    assert_eq!(serial.basis.samples, 38);
    assert!(!serial.witnesses.is_empty());
    assert!(serial
        .witnesses
        .windows(2)
        .all(|pair| pair[0].trace < pair[1].trace));
    for witness in &serial.witnesses {
        // The kept witnesses violate CoinGone by drawing the zero outcome.
        assert_eq!(witness.steps.len(), 1);
        assert_eq!(witness.path_probability, ratio(1, 5));
    }
}

/// Empirical false-rejection rate for a known `p = 4/5` is below α. The
/// companion calculation is a negative control: halving N makes the stated
/// Hoeffding/Okamoto tail bound exceed α, so that test-only change would fail.
#[trace("ST-4")]
#[test]
fn okamoto_error_rate_is_at_most_alpha() {
    const ALPHA: f64 = 0.05;
    const IOTA: f64 = 0.2;
    const SEEDS: u64 = 1_024;
    let exact_probability = weighted_coin_probability(4, 1);
    let claim = "probabilistic CoinGone using ev on M over (c: M::Coin) under Even on origin \
        with alpha 0.05, beta 0.05, indifference 0.2 \
        { probability >= 0.5 [ eventually[1,1] holds(c.v = 1) ] }";
    let model = world_with_weights(claim, 4, 1);
    assert_eq!(exact_probability, ratio(4, 5));

    let samples = 38_u64;
    let mut wrong = 0_u64;
    for seed in 0..SEEDS {
        let verdict = completed_decision(&model, seed, StatisticalMethod::Okamoto);
        assert_eq!(verdict.basis.samples, samples);
        assert_eq!(verdict.basis.method, StatisticalMethod::Okamoto);
        if verdict.decision == fsl_replay::statistical::Decision::Rejected {
            wrong += 1;
        }
    }
    assert!(
        wrong as f64 / SEEDS as f64 <= ALPHA,
        "false-rejection rate was {wrong}/{SEEDS}, above α={ALPHA}"
    );

    let okamoto_tail_bound = |n: u64| (-2.0 * n as f64 * IOTA * IOTA).exp();
    assert!(okamoto_tail_bound(samples) <= ALPHA);
    assert!(
        okamoto_tail_bound(samples / 2) > ALPHA,
        "halving N must invalidate the Okamoto tail-bound check"
    );
}

/// SPRT's false rejection and false acceptance rates stay within α and β on
/// opposite sides of the indifference region, for fixed seeds.
#[trace("ST-5")]
#[test]
fn sprt_false_accept_and_false_reject_rates_are_at_most_beta_and_alpha() {
    const ALPHA: f64 = 0.05;
    const BETA: f64 = 0.05;
    const SEEDS: u64 = 1_024;
    let claim = |alpha: &str, beta: &str| {
        format!(
            "probabilistic CoinGone using ev on M over (c: M::Coin) under Even on origin \
             with alpha {alpha}, beta {beta}, indifference 0.1 \
             {{ probability >= 0.5 [ eventually[1,1] holds(c.v = 1) ] }}"
        )
    };
    let high = world_with_weights(&claim("0.05", "0.05"), 3, 1);
    let low = world_with_weights(&claim("0.05", "0.05"), 1, 3);
    let exact_high = weighted_coin_probability(3, 1);
    let exact_low = weighted_coin_probability(1, 3);
    assert!(fixture_less(&ratio(3, 5), &exact_high));
    assert!(fixture_less(&exact_low, &ratio(2, 5)));

    let mut false_reject = 0_u64;
    let mut false_accept = 0_u64;
    for seed in 0..SEEDS {
        let high_verdict = completed_decision(&high, seed, StatisticalMethod::Sprt);
        let low_verdict = completed_decision(&low, seed, StatisticalMethod::Sprt);
        assert_eq!(high_verdict.basis.method, StatisticalMethod::Sprt);
        assert_eq!(low_verdict.basis.method, StatisticalMethod::Sprt);
        if high_verdict.decision == fsl_replay::statistical::Decision::Rejected {
            false_reject += 1;
        }
        if low_verdict.decision == fsl_replay::statistical::Decision::Accepted {
            false_accept += 1;
        }
    }
    assert!(
        false_reject as f64 / SEEDS as f64 <= ALPHA,
        "false-rejection rate was {false_reject}/{SEEDS}, above α={ALPHA}"
    );
    assert!(
        false_accept as f64 / SEEDS as f64 <= BETA,
        "false-acceptance rate was {false_accept}/{SEEDS}, above β={BETA}"
    );
}

/// Regenerative intervals cover the exact long-run fraction at the two-sided
/// level implied by the method's one-sided alpha and beta tail bounds over a
/// fixed collection of independent seeds.
#[trace("ST-7")]
#[test]
fn regenerative_estimate_covers_the_exact_value_at_its_confidence_level() {
    const SEEDS: u64 = 1_024;
    // ST-7 uses z_(1 - min(alpha, beta)) on both sides, so equal 5% tails
    // imply 90% central interval coverage.
    const CENTRAL_COVERAGE: f64 = 0.90;
    const SAMPLING_SLACK: f64 = 0.02;
    let exact_probability = ratio(1, 2);
    let claim = "probabilistic CoinGone using ev on M over (c: M::Coin) under Even on origin \
        with alpha 0.05, beta 0.05, indifference 0.2 \
        { long_run_fraction holds(c.v = 1) >= 0.5 }";
    let model = world(claim);
    let mut covered = 0_u64;

    for seed in 0..SEEDS {
        let verdict = completed_decision(
            &model,
            seed,
            StatisticalMethod::Regenerative { min_cycles: 100 },
        );
        assert_eq!(
            verdict.basis.method,
            StatisticalMethod::Regenerative { min_cycles: 100 }
        );
        let (lower, upper) = verdict.tests[0]
            .interval
            .as_ref()
            .expect("a decided regenerative test reports an interval");
        if !fixture_less(&exact_probability, lower) && !fixture_less(upper, &exact_probability) {
            covered += 1;
        }
    }

    assert!(
        covered as f64 / SEEDS as f64 >= CENTRAL_COVERAGE - SAMPLING_SLACK,
        "coverage was {covered}/{SEEDS}, below the {CENTRAL_COVERAGE} central coverage implied by the 5% one-sided tails minus {SAMPLING_SLACK} sampling slack"
    );
}
