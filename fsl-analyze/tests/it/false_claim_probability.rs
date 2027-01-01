// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 false-claim corpus entries for EN-5 routes (QSL-3501): each test
//! takes a false claim, builds a self-consistent certificate for it from the
//! proof of a true neighbour over the same product (only the claim's name and
//! bound, which its identity and formula keys spell, are changed), and
//! asserts that the in-process check entry rejects it with the semantic rule
//! the corpus entry names and that analysis does not settle the claim
//! `proved`. The truth of each claim is derived by hand in the test. For the
//! witness route R-21 the claim is true and a refutation forged for it is not
//! reproduced.

use crate::long_run_certificate::availability_with_claims;
use crate::prob_world::{self, World};
use crate::probability_forgery_support::{
    accepted, check, proof, rational, rejected_rule, retarget, settled,
};
use fsl_analyze::analyze::claim_identity;
use fsl_replay::{ProbabilityCertificateRule, TerminalValue};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

/// Claim `truth` is proved and its certificate accepted; that certificate
/// written for claim `falsity` is rejected `rule`, and `falsity` is refuted.
fn forged_from_the_true_neighbour(
    world: &World,
    truth: &str,
    falsity: &str,
    bounds: (&str, &str),
    rule: ProbabilityCertificateRule,
) {
    let document = proof(world, truth);
    assert!(accepted(&check(world, truth, &document)), "{truth}");
    let forged = retarget(&document, &[(truth, falsity), bounds]);
    assert_ne!(forged["identity"], document["identity"]);
    let checked = check(world, falsity, &forged);
    assert_eq!(
        rejected_rule(&checked),
        Some(rule),
        "{falsity}: {checked:?}"
    );
    assert!(
        matches!(
            settled(world, falsity).native_value(),
            TerminalValue::Refuted
        ),
        "{falsity}"
    );
}

/// R-1, `reachability/v1` with an `over` binding: delivery of the bound
/// message `m` within two steps under `Even`.
///
/// Hand derivation: each step sends `a` or `b` with 1/2; `a` is lost with
/// 1/10 and `b` with 1/5, so a send is lost with 3/20. `m` is undelivered
/// after two sends with `(3/20)^2 = 9/400`, so the mass is `391/400 =
/// 0.9775`: at least 0.97 holds and at least 0.98 (`49/50`) is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r1_a_bound_reachability_above_its_hand_value_is_rejected_threshold_missed() {
    let world = World::new(&prob_world::link(
        "probabilistic TrueDelivery using ev on M over (m: M::Msg) under Even on origin { probability >= 0.97 [ eventually[0,2] holds(m.delivered) ] }\n\
         probabilistic FalseDelivery using ev on M over (m: M::Msg) under Even on origin { probability >= 0.98 [ eventually[0,2] holds(m.delivered) ] }\n",
    ));
    forged_from_the_true_neighbour(
        &world,
        "TrueDelivery",
        "FalseDelivery",
        ("97/100", "49/50"),
        ProbabilityCertificateRule::ThresholdMissed,
    );
}

/// R-11, `cyclic-mdp-fair-eventual/v1`: from `s` the scheduler may `wait`
/// forever, but strong fairness to `go` makes it take `go`, which reaches `g`
/// or `f` with 1/2 each and stops.
///
/// Hand derivation: every fair scheduler takes `go` exactly once from `s`,
/// so the fair minimum of `eventually g` is 1/2: at least 1/2 holds and at
/// least 3/5 is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r11_a_fair_eventual_above_its_hand_minimum_is_rejected_threshold_missed() {
    let world = World::new(&prob_world::fair_bounds_w(
        "probabilistic TrueFair using inf on M over (w: M::W) under every scheduler fair strong W::go on origin { probability >= rational(1,2) [ eventually holds(w.g) ] }\n\
         probabilistic FalseFair using inf on M over (w: M::W) under every scheduler fair strong W::go on origin { probability >= rational(3,5) [ eventually holds(w.g) ] }",
    ));
    forged_from_the_true_neighbour(
        &world,
        "TrueFair",
        "FalseFair",
        ("1/2", "3/5"),
        ProbabilityCertificateRule::ThresholdMissed,
    );
}

/// R-12, `finite-horizon-measure/v1`: a `<= c` quantile of the steps to
/// delivery over every scheduler.
///
/// Hand derivation: `quantile q of M <= 1` holds when every scheduler
/// delivers at the first send with mass at least `q`. The first send is lost
/// with 1/10 (`a`) or 1/5 (`b`), so the minimum mass is `4/5`: level 0.8
/// holds and level 0.85 (`17/20`) is false.
///
/// The exact document of a quantile over every scheduler takes the `shifted`
/// payoff (FR-1042): every value is the mass less the level, and the claim
/// side needs at least 0 at the start. Written for level 17/20 the level
/// member changes and every value moves down by `17/20 - 4/5 = 1/20`, which
/// keeps each state's equation (its successors' weights sum to one), and the
/// start's value `-1/20` misses 0.
#[trace("FR-1051-AC-16")]
#[test]
fn r12_a_quantile_above_its_hand_mass_is_rejected_threshold_missed() {
    let world = World::new(&prob_world::link(
        "probabilistic TrueQuantile using ev on M over (m: M::Msg) under every scheduler on origin { quantile 0.8 of (steps from holds(true) until holds(m.delivered) within 4) <= 1 }\n\
         probabilistic FalseQuantile using ev on M over (m: M::Msg) under every scheduler on origin { quantile 0.85 of (steps from holds(true) until holds(m.delivered) within 4) <= 1 }\n",
    ));
    let document = proof(&world, "TrueQuantile");
    assert!(accepted(&check(&world, "TrueQuantile", &document)));
    assert_eq!(document["objective"]["payoff"], "shifted");
    assert_eq!(document["objective"]["measure"]["level"], rational(4, 5));
    let mut forged = retarget(
        &document,
        &[("TrueQuantile", "FalseQuantile"), ("4/5", "17/20")],
    );
    forged["objective"]["measure"]["level"] = rational(17, 20);
    let part = |value: &serde_json::Value, name: &str| {
        value[name].as_str().unwrap().parse::<i64>().unwrap()
    };
    let shift = fixture_rational(-1, 20);
    for row in forged["values"].as_array_mut().unwrap() {
        let original = fixture_rational(
            part(&row["value"], "numerator"),
            part(&row["value"], "denominator"),
        );
        let value = fixture_add(&original, &shift);
        row["value"] = serde_json::json!({
            "numerator": value.numerator().fixture_to_string(),
            "denominator": value.denominator().fixture_to_string()
        });
    }
    let checked = check(&world, "FalseQuantile", &forged);
    assert_eq!(
        rejected_rule(&checked),
        Some(ProbabilityCertificateRule::ThresholdMissed),
        "{checked:?}"
    );
    assert!(matches!(
        settled(&world, "FalseQuantile").native_value(),
        TerminalValue::Refuted
    ));
}

/// R-1, `reachability/v1`, exact, over two initial states at default limits.
///
/// Hand derivation: from `phase = 0` the loop ends in 1 or 3 in the ratio 1:1,
/// so 1/2; from `phase = 2` in the ratio 3:1, so 3/4. `>=` takes the least:
/// at least 3/5 is false, though 3/4 meets it. `<=` takes the greatest: at
/// most 3/5 is false, though 1/2 meets it.
#[trace("FR-1051-AC-16", "FR-1042-AC-36", "FR-203-AC-23")]
#[test]
fn r1_a_reachability_a_later_initial_state_misses_is_rejected_threshold_missed() {
    let half = fixture_rational(1, 2);
    let three_quarters = fixture_rational(3, 4);
    let mut wrong = Vec::new();
    for order in [[0, 2], [2, 0]] {
        let world = crate::several_initial_bounds::reachability(&order);
        let states = order.map(|phase| if phase == 0 { &half } else { &three_quarters });
        for (truth, falsity, claim_value) in
            [("Low", "High", &half), ("Wide", "Tight", &three_quarters)]
        {
            let record = crate::several_initial_bounds::run(&world, truth, |_| {});
            let (basis, document) = crate::several_initial_bounds::proved(&record);
            let fsl_replay::ProofBasis::ExactValue { value, entries, .. } = basis else {
                panic!("{order:?} {truth}: an exact value: {basis:?}");
            };
            let listed = entries
                .iter()
                .map(|entry| match &entry.value {
                    fsl_replay::ExactOrBounds::Exact { value } => Some(value.value()),
                    fsl_replay::ExactOrBounds::Bounds { .. } => None,
                })
                .collect::<Vec<_>>();
            if value.value() != claim_value || listed != states.map(Some) {
                wrong.push(format!(
                    "{order:?} {truth}: value {value:?}, entries {listed:?}"
                ));
            }
            let forged = crate::several_initial_bounds::for_claim(&world, falsity, &document);
            let checked = check(&world, falsity, &forged);
            if rejected_rule(&checked) != Some(ProbabilityCertificateRule::ThresholdMissed) {
                wrong.push(format!("{order:?} {falsity}: {checked:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// R-13, `value-bounds/v1`, expected reward over two initial states past the
/// rational budget.
///
/// Hand derivation: from `phase = 0` only `fast` is enabled, costing 20 a try
/// and succeeding with 1/2, so 40 expected; from `phase = 2` only `slow`,
/// costing 1 and succeeding with 1/10, so 10. The claim takes the least, 10:
/// at least 1/2 holds and at least 15 is false, though 40 meets it.
#[trace("FR-1051-AC-16", "FR-1042-AC-36")]
#[test]
fn r13_a_value_bound_a_later_initial_state_misses_is_rejected_threshold_missed() {
    for order in [[0, 2], [2, 0]] {
        let world = crate::several_initial_bounds::costs(&order);
        let record = crate::several_initial_bounds::run(&world, "True", |limits| {
            limits.max_rational_bits = 5;
        });
        let (basis, document) = crate::several_initial_bounds::proved(&record);
        assert!(matches!(basis, fsl_replay::ProofBasis::ValueBounds { .. }));
        assert!(accepted(&check(&world, "True", &document)), "{order:?}");
        let forged = crate::several_initial_bounds::for_claim(&world, "False", &document);
        let checked = check(&world, "False", &forged);
        assert_eq!(
            rejected_rule(&checked),
            Some(ProbabilityCertificateRule::ThresholdMissed),
            "{order:?}: {checked:?}"
        );
        let record = crate::several_initial_bounds::run(&world, "False", |limits| {
            limits.max_rational_bits = 5;
        });
        assert!(
            !matches!(
                record.terminal().map(|terminal| terminal.value()),
                Some(TerminalValue::Proved { .. })
            ),
            "{order:?}: {record:#?}"
        );
    }
}

const EACH: &str = "probabilistic TrueEach using inf on M under Even on each (k: M::Msg) when (not k.delivered) { probability >= rational(9,10) [ eventually holds(k.delivered) ] }\n\
     probabilistic FalseEach using inf on M under Even on each (k: M::Msg) when (not k.delivered) { probability >= rational(99,100) [ eventually holds(k.delivered) ] }\n";

/// R-14, `on-each-reachability/v1` (not yet covered by the reference).
///
/// Hand derivation: the one message `m` starts undelivered, so its instance
/// activates at the start, and it makes at most two sends (`attempts < 2`).
/// Under `Even` a send is lost with `1/2 * 1/10 + 1/2 * 1/5 = 3/20`, so the
/// conditional mass of delivery is `1 - (3/20)^2 = 391/400`: at least 9/10
/// holds and at least 99/100 is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r14_an_on_each_reachability_above_its_hand_value_is_rejected_threshold_missed() {
    let world = World::new(&prob_world::link(EACH));
    forged_from_the_true_neighbour(
        &world,
        "TrueEach",
        "FalseEach",
        ("9/10", "99/100"),
        ProbabilityCertificateRule::ThresholdMissed,
    );
}

/// R-15, `dtmc-long-run/v1`: the long-run fraction of `phase = 0` under
/// `Steady`.
///
/// Hand derivation: only `tick` is enabled at phase 0 and only `repair` at
/// phase 1, so the workload is a two-state chain leaving 0 with 1/2000 and
/// leaving 1 with 9/10. Its stationary mass at 0 is `(9/10) / (9/10 +
/// 1/2000) = 1800/1801`: at least 1800/1801 holds and at least 1801/1802 is
/// false.
#[trace("FR-1051-AC-16")]
#[test]
fn r15_a_long_run_fraction_above_its_hand_value_is_rejected_threshold_missed() {
    let world = availability_with_claims(
        "probabilistic TrueRun using inf on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.phase = 0) >= rational(1800,1801) }\n\
         probabilistic FalseRun using inf on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.phase = 0) >= rational(1801,1802) }\n"
            .to_owned(),
        "",
    );
    forged_from_the_true_neighbour(
        &world,
        "TrueRun",
        "FalseRun",
        ("1800/1801", "1801/1802"),
        ProbabilityCertificateRule::ThresholdMissed,
    );
}

/// R-16, `dtmc-weighted-long-run/v1`: the same chain, each step weighted by
/// the reward of its operation, `tick` 1 and `repair` 3.
///
/// Hand derivation: the stationary masses are 1800/1801 at phase 0, where
/// `tick` (weight 1) is taken, and 1/1801 at phase 1, where `repair` (weight
/// 3) is taken, so the weighted fraction of `phase = 0` is `1800 / (1800 +
/// 3) = 600/601`: at least 600/601 holds and at least 601/602 is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r16_a_weighted_long_run_fraction_above_its_hand_value_is_rejected_threshold_missed() {
    let world = availability_with_claims(
        "probabilistic TrueWeighted using inf on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.phase = 0) weighted by cost >= rational(600,601) }\n\
         probabilistic FalseWeighted using inf on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.phase = 0) weighted by cost >= rational(601,602) }\n"
            .to_owned(),
        "reward cost on Server::tick = 1;\nreward cost on Server::repair = 3;\n",
    );
    forged_from_the_true_neighbour(
        &world,
        "TrueWeighted",
        "FalseWeighted",
        ("600/601", "601/602"),
        ProbabilityCertificateRule::ThresholdMissed,
    );
}

/// R-21, the `on each` witness route: `TrueEach` holds (391/400 is at least
/// 9/10, derived for R-14). The refutation the analyzer writes for
/// `FalseEach` is reproduced for `FalseEach`; written for `TrueEach` it names
/// the same instance and paths, and the replay does not reproduce it
/// (`Parity`), because the mass it recomputes meets the bound.
#[trace("FR-1051-AC-16")]
#[test]
fn r21_an_on_each_refutation_forged_for_a_true_claim_is_not_reproduced() {
    use filament_exact::Cancel;
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item_witness_tampered, Engines};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{ModelCheckLimits, ProbabilityWitnessReplay};
    use std::cell::Cell;

    let world = World::new(&prob_world::link(EACH));
    let checked = Cell::new(false);
    let subject = world.checker();
    let claims = world.package.checked().probabilistic_model().claims();
    let replay = |evidence: &fsl_replay::ProbabilisticCounterexample, name: &str| {
        subject
            .replay_on_each_witness(
                claims,
                &claim_identity(world.claim(name)).unwrap(),
                evidence,
                crate::long_run_support::limits(),
                64,
                &Cancel::new(),
            )
            .expect("the replay completes")
    };
    let record = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("the analyzer engines are available"),
            vec![exact_probabilistic_item_witness_tampered(
                RequestIndex::new(0),
                world.request("FalseEach", ModelCheckLimits::default()),
                |witness| {
                    assert!(witness.instance.is_some(), "the selected on-each instance is retained");
                    assert!(witness.paths.len() > 1, "the production witness retains draw branches");
                    assert!(
                        witness
                            .paths
                            .iter()
                            .all(|path| path.steps.iter().any(|step| step.draw.is_some())),
                        "each emitted branch carries its random draw"
                    );
                    let branch_keys = witness
                        .paths
                        .iter()
                        .map(|path| {
                            path.steps
                                .iter()
                                .map(|step| step.post_key.as_bytes().to_vec())
                                .collect::<Vec<_>>()
                        })
                        .collect::<std::collections::BTreeSet<_>>();
                    assert!(branch_keys.len() > 1, "draw branches retain distinct destinations");
                    eprintln!(
                        "QSL-5142 production-on-each instance_present={} branches={} emitted_path_steps={}",
                        witness.instance.is_some(),
                        witness.paths.len(),
                        witness.paths.iter().map(|path| path.steps.len()).sum::<usize>(),
                    );
                    assert!(matches!(
                        replay(witness, "FalseEach"),
                        ProbabilityWitnessReplay::Reproduced(_)
                    ));
                    let original = std::mem::replace(
                        &mut witness.item,
                        claim_identity(world.claim("TrueEach")).unwrap(),
                    );
                    assert!(matches!(
                        replay(witness, "TrueEach"),
                        ProbabilityWitnessReplay::Parity
                    ));
                    witness.item = original;
                    checked.set(true);
                },
                crate::route::value_limits(),
            )],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(matches!(
        record
            .terminal()
            .map(|terminal| terminal.value().native_value()),
        Some(TerminalValue::Refuted)
    ));
    assert!(checked.get(), "the refutation carries a witness");
    assert!(matches!(
        settled(&world, "TrueEach"),
        TerminalValue::Proved { .. }
    ));
}
