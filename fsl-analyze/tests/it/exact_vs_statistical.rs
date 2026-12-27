// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5 exact values fall inside EN-4's fixed-seed statistical intervals on
//! the same finite Markov chains (TC-624).

use filament_exact::{Cancel, Rational};
use filament_semantic_value::selection::DefinitionRef;
use fsl_analyze::analyze::settle_exact_engine_report;
use fsl_analyze::statistical::{check_statistical, StatisticalRequest, DEFAULT_MAX_WITNESSES};
use fsl_replay::statistical::{Decision, StatisticalLimits, StatisticalMethod, StatisticalOutcome};
use fsl_replay::{ModelCheckLimits, TerminalValue};
use fsl_replay_base::test_support::{fixture_add, fixture_less, fixture_rational, FixtureCheckedCopy};
use ix_trace_rs::trace;

use crate::prob_world::{self, World};

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn sampler() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
        .expect("a valid sampler identity")
}

fn world(success_weight: u32, threshold: &str, confidence: Option<&str>, event: &str) -> World {
    let confidence = confidence.map_or_else(String::new, |value| format!(" with {value}"));
    let claim = format!(
        "probabilistic Cross using ev on M over (s: M::Server) under Steady on origin \
         {confidence} \
         {{ probability >= {threshold} [ {event} ] }}"
    );
    let mut model = prob_world::service(&claim);
    let failure_weight = 100 - success_weight;
    model.body = model.body.replace(
        "true: 98, false: 2",
        &format!("true: {success_weight}, false: {failure_weight}"),
    );
    World::new(&model)
}

fn exact_value(world: &World) -> Rational {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = settle_exact_engine_report(
        world.request("Cross", ModelCheckLimits::default()),
        &mut output_owner,
        &Cancel::new(),
        output_limits.value,
    )
    .expect("the declared exact request admits terminal settlement");
    let terminal = record.terminal().expect("EN-5 settles the exact item");
    assert!(matches!(terminal.value(), TerminalValue::Proved { .. }));
    record
        .exact_probabilistic
        .as_ref()
        .expect("a proved EN-5 item carries its checked exact value")
        .value
        .fixture_copy()
}

fn exact_decision(world: &World) -> Decision {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = settle_exact_engine_report(
        world.request("Cross", ModelCheckLimits::default()),
        &mut output_owner,
        &Cancel::new(),
        output_limits.value,
    )
    .expect("the declared exact request admits terminal settlement");
    let terminal = record.terminal().expect("EN-5 settles the threshold claim");
    match terminal.value() {
        TerminalValue::Proved { .. } => Decision::Accepted,
        TerminalValue::Refuted => Decision::Rejected,
        other => panic!("expected an exact threshold verdict, got {other:?}"),
    }
}

fn statistical_interval(world: &World, seed: u64) -> (Rational, Rational, Decision) {
    let outcome = check_statistical(
        StatisticalRequest {
            workers: 1,
            audit_samples: None,
            subject: world.subject(),
            claim: world.claim("Cross"),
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
    .expect("the bounded claim is admitted by EN-4");
    let StatisticalOutcome::Completed(verdict) = outcome else {
        panic!("expected a completed statistical run, got {outcome:?}");
    };
    let [test] = verdict.tests.as_slice() else {
        panic!(
            "one initial server gives one statistical test, got {}",
            verdict.tests.len()
        );
    };
    let (lower, upper) = test
        .interval
        .as_ref()
        .expect("Clopper-Pearson reports an interval");
    (lower.fixture_copy(), upper.fixture_copy(), test.decision)
}

fn interval_contains(lower: &Rational, upper: &Rational, value: &Rational) -> bool {
    !fixture_less(value, lower) && !fixture_less(upper, value)
}

struct Case {
    name: &'static str,
    success_weight: u32,
    event: &'static str,
    expected: Rational,
    seed: u64,
}

fn cases() -> [Case; 5] {
    [
        Case {
            name: "near-zero reachability",
            success_weight: 1,
            event: "eventually[0,2] holds(s.phase = 2)",
            expected: ratio(1, 100),
            seed: 7,
        },
        Case {
            name: "bounded until steps",
            success_weight: 15,
            event: "steps from holds(true) until holds(s.phase = 2) within 3 <= 2",
            expected: ratio(3, 20),
            seed: 11,
        },
        Case {
            name: "bounded reward",
            success_weight: 10,
            event:
                "accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) within 3 <= 1",
            expected: ratio(9, 100),
            seed: 13,
        },
        Case {
            name: "near-one reachability",
            success_weight: 90,
            event: "eventually[0,2] holds(s.phase = 2)",
            expected: ratio(9, 10),
            seed: 23,
        },
        Case {
            name: "near-one bounded reward",
            success_weight: 99,
            event:
                "accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) within 3 <= 1",
            expected: ratio(891, 1000),
            seed: 19,
        },
    ]
}

/// Fixed-seed EN-4 intervals contain EN-5 values for five weighted chains,
/// covering bounded reachability, bounded until and a bounded reward measure.
/// Statistical claims use alpha/beta 0.05 and indifference 0.1; seeds 7, 11,
/// 13, 23 and 19 keep each value inside its interval on this deterministic
/// test run. Exact-only claims omit confidence parameters and use threshold
/// 0.0001 so EN-5 returns values even for refuted 0.5 threshold claims.
#[trace("TC-624")]
#[test]
fn exact_value_is_inside_the_statistical_interval() {
    for case in cases() {
        let exact_world = world(case.success_weight, "0.0001", None, case.event);
        let value = exact_value(&exact_world);
        assert_eq!(
            value, case.expected,
            "the independently derived value for {}",
            case.name
        );

        let statistical_world = world(
            case.success_weight,
            "0.5",
            Some("alpha 0.05, beta 0.05, indifference 0.1"),
            case.event,
        );
        let (lower, upper, _) = statistical_interval(&statistical_world, case.seed);
        assert!(
            interval_contains(&lower, &upper, &value),
            "EN-5 value {value:?} for {} lies outside EN-4 interval [{lower:?}, {upper:?}]",
            case.name
        );
    }
}

/// Both engines agree on each fixed-seed claim whose exact value is far from
/// its 0.5 probability threshold.
#[trace("TC-624")]
#[test]
fn exact_and_statistical_agree_on_threshold_claims() {
    for case in cases() {
        let exact_world = world(
            case.success_weight,
            "0.5",
            Some("alpha 0.05, beta 0.05, indifference 0.1"),
            case.event,
        );
        let value = case.expected;
        let exact_decision = exact_decision(&exact_world);

        let (lower, upper, decision) = statistical_interval(&exact_world, case.seed);
        assert!(
            interval_contains(&lower, &upper, &value),
            "EN-5 value {value:?} for {} lies outside EN-4 interval [{lower:?}, {upper:?}]",
            case.name
        );
        assert_eq!(
            decision, exact_decision,
            "far-from-threshold decision differs for {} at exact value {value:?}",
            case.name
        );
    }
}

/// The same containment assertion rejects a small error from a test-only
/// exact engine, so an inaccurate exact answer cannot make the cross-check pass.
#[trace("TC-624")]
#[test]
fn a_small_exact_engine_error_fails_the_interval_containment_check() {
    let lower = ratio(999, 2000);
    let upper = ratio(1001, 2000);
    let exact = ratio(1, 2);
    let test_engine_value = fixture_add(&exact, &ratio(1, 1000));

    assert!(interval_contains(&lower, &upper, &exact));
    assert!(
        !interval_contains(&lower, &upper, &test_engine_value),
        "the comparison must catch an exact engine whose value is off by 0.001"
    );
}
