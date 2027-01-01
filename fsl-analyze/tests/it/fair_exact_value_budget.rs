// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fair reachability keeps exact evidence when its values fit the rational
//! budget; only values past it take FR-1042's interval route.

use base64::Engine as _;
use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::{
    analyze_items, claim_identity, exact_probabilistic_item,
    exact_probabilistic_item_with_evidence, AnalyzeRecord, Engines,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::evidence::EvidenceMode;
use fsl_replay::{
    ExactProbabilityCertificateCheck, IncompleteCause, ModelCheckLimit, ModelCheckLimits,
    ProbabilityCertificateLocus, ProbabilityCertificateRule, ProofBasis, TerminalValue,
};
use ix_trace_rs::trace;

use crate::prob_world::{self, World};
use fsl_replay_base::test_support::{fixture_less, fixture_rational, fixture_sub};

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

/// Settle `claim` with `max_precision_bits` 16 and a `max_rational_bits`
/// budget below 8 × 16 bits, the working budget of the fair solve.
fn settle_with_budget(world: &World, claim: &str, max_rational_bits: u64) -> AnalyzeRecord {
    settle_with_budget_mode(world, claim, max_rational_bits, EvidenceMode::Checked)
}

fn settle_with_budget_mode(
    world: &World,
    claim: &str,
    max_rational_bits: u64,
    mode: EvidenceMode,
) -> AnalyzeRecord {
    let mut request = world.request(claim, ModelCheckLimits::default());
    request.limits.max_precision_bits = 16;
    request.limits.max_rational_bits = max_rational_bits;
    settle_fair_request(request, mode)
}

fn settle_fair_request(
    mut request: fsl_analyze::exact_probabilistic::ProductRequest<'_>,
    mode: EvidenceMode,
) -> AnalyzeRecord {
    if !mode.is_checked() {
        request.limits.document.bytes = 1;
    }
    {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("the linked engines are admitted"),
            vec![exact_probabilistic_item_with_evidence(
                fsl_foundation::RequestIndex::new(0),
                request,
                crate::route::value_limits(),
                mode,
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0)
}

#[trace("FR-1041-AC-1", "FR-203-AC-8")]
#[test]
fn ordinary_fair_reachability_uses_no_certificate_byte_budget() {
    let world = World::new(&prob_world::fair_bounds_w(
        "probabilistic FairMin using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,3) [ eventually holds(w.g) ] }",
    ));
    for (bits, interval) in [(2, false), (1, true)] {
        let record = settle_with_budget_mode(&world, "FairMin", bits, EvidenceMode::Off);
        let terminal = record.terminal().expect("the fair claim settles");
        let TerminalValue::Proved {
            basis,
            certification: fsl_replay::Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("ordinary fair proof: {terminal:?}");
        };
        assert_eq!(matches!(basis, ProofBasis::ValueBounds { .. }), interval);
        assert!(terminal.exact_certificate_document().is_none());
    }
}

/// FR-1041-AC-1: the fair minimum 1/2 (one-bit numerator, two-bit
/// denominator) fits a two-bit budget, so it settles `ExactValue`.
#[trace("TC-3150", "FR-1041-AC-1")]
#[test]
fn fair_reachability_keeps_an_exact_value_with_a_small_rational_budget() {
    let world = World::new(&prob_world::fair_bounds_w(
        "probabilistic FairMin using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,2) [ eventually holds(w.g) ] }",
    ));
    let record = settle_with_budget(&world, "FairMin", 2);
    let terminal = record.terminal().expect("the fair claim settles");
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        ..
    } = terminal.value()
    else {
        panic!("the exact value 1/2 fits the two-bit budget: {terminal:?}");
    };
    assert_eq!(value.value(), &ratio(1, 2));
}

/// FR-1041-AC-3: the drift model's fair values (0 and 1) and its fair
/// witness's exact chain fit a 32-bit budget, below the fair solve's 128-bit
/// working budget, so `>= 1/4` is refuted by FR-202's fair evidence rather than
/// stopping at `max_rational_bits`.
#[trace("TC-3150", "FR-1041-AC-3")]
#[test]
fn fair_reachability_refutes_with_fair_evidence_under_a_small_fitting_budget() {
    let world = World::new(&prob_world::fair_drift(
        "probabilistic DriftRefuted using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,4) [ eventually holds(w.g) ] }",
    ));
    let record = settle_with_budget(&world, "DriftRefuted", 32);
    assert!(
        matches!(
            record
                .terminal()
                .expect("the fair claim settles")
                .value()
                .native_value(),
            TerminalValue::Refuted
        ),
        "{record:#?}"
    );
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("strict replay accepted the fair counterexample")
        .evidence();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system =
        fsl_eval::simulation::model::ModelSystem::new(world.subject().simulation, &mut exec)
            .expect("checked W model");
    let initial = &system
        .try_initial(&mut exec)
        .expect("the initial states construct")[0];
    let actions = system
        .actions(initial, &mut exec)
        .expect("initial actions")
        .expect("resolved initial actions");
    let drift = actions
        .iter()
        .find(|action| action.identity.operation.contains("drift"))
        .expect("drift is enabled at s");
    let drift = fsl_replay::Schedule::of(&system, &drift.identity).expect("canonical schedule");
    assert!(
        witness.scheduler.iter().any(|(key, choice)| {
            key == &witness.initial_key
                && matches!(
                    choice,
                    fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action)
                        if action == &fsl_replay::ProductAction::Identity(drift.clone())
                )
        }),
        "FR-202 fair evidence: the replayed scheduler takes drift from s into u: {witness:#?}"
    );
}

/// FR-1041-AC-8: `R`'s fair minimum 3/23 has a five-bit denominator, past a
/// four-bit budget, and fails `>= 1/2`. The fair witness's path `s` `go` `f`
/// has mass 3/4, which fits, so the claim is refuted by FR-202's
/// fair evidence instead of stopping at `max_rational_bits`.
#[trace("TC-3150", "FR-1041-AC-8")]
#[test]
fn fair_reachability_refutes_past_the_rational_budget_with_fair_evidence() {
    let world = World::new(&prob_world::fair_retry(
        "probabilistic RetryRefuted using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,2) [ eventually holds(w.g) ] }",
    ));
    let record = settle_with_budget(&world, "RetryRefuted", 4);
    assert!(
        matches!(
            record
                .terminal()
                .expect("the fair claim settles")
                .value()
                .native_value(),
            TerminalValue::Refuted
        ),
        "{record:#?}"
    );
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("strict replay accepted the fair counterexample")
        .evidence();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system =
        fsl_eval::simulation::model::ModelSystem::new(world.subject().simulation, &mut exec)
            .expect("checked R model");
    let initial = &system
        .try_initial(&mut exec)
        .expect("the initial states construct")[0];
    let actions = system
        .actions(initial, &mut exec)
        .expect("initial actions")
        .expect("resolved initial actions");
    let go = actions
        .iter()
        .find(|action| action.identity.operation.contains("go"))
        .expect("go is enabled at s");
    let go = fsl_replay::ProductAction::Identity(
        fsl_replay::Schedule::of(&system, &go.identity).expect("canonical schedule"),
    );
    assert!(
        witness.scheduler.iter().any(|(key, choice)| {
            key == &witness.initial_key
                && match choice {
                    fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action) => {
                        action == &go
                    }
                    fsl_replay::ProbabilisticSchedulerChoice::Randomized(rows) => {
                        rows.iter().any(|(action, weight)| {
                            action == &go && fixture_less(&ratio(0, 1), weight)
                        })
                    }
                }
        }),
        "FR-202 fair evidence: the replayed scheduler takes go at s: {witness:#?}"
    );
}

/// FR-1041-AC-9: the fair minimum 1/3 of `W` with `go` reaching `g` with 1/3
/// is past a one-bit budget and meets `>= 1/3` exactly, but its bounds
/// rounded at `max_precision_bits` 16 contain 1/3, so the claim settles
/// `PrecisionBudget` with those bounds.
#[trace("TC-3150", "FR-1041-AC-9")]
#[test]
fn fair_bounds_containing_the_threshold_settle_the_precision_budget() {
    // The fair minimum and the maximum (through `go`) are both 1/3, so each
    // bound holds exactly and its claim-side end misses at 16 bits.
    let world = World::new(&prob_world::fair_weighted_w(
        1,
        2,
        "probabilistic ThirdMin using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,3) [ eventually holds(w.g) ] }\n\
         probabilistic ThirdMax using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability <= rational(1,3) [ eventually holds(w.g) ] }",
    ));
    for claim in ["ThirdMin", "ThirdMax"] {
        let record = settle_with_budget(&world, claim, 1);
        let terminal = record.terminal().expect("the fair claim settles");
        let TerminalValue::Incomplete(IncompleteCause::PrecisionBudget { lower, upper }) =
            terminal.value()
        else {
            panic!("{claim}: rounded bounds contain the threshold: {record:#?}");
        };
        let (lower, upper) = (lower.value(), upper.value());
        assert!(
            fixture_less(lower, &ratio(1, 3)) && fixture_less(&ratio(1, 3), upper),
            "{claim}: {lower:?} {upper:?}"
        );
        let ulp = ratio(1, 1 << 16);
        assert!(
            !fixture_less(&ulp, &fixture_sub(upper, lower)),
            "{claim}: the bounds are one 16-bit step apart: {lower:?} {upper:?}"
        );
        assert!(terminal.exact_certificate_document().is_none());
        assert!(terminal.exact_counterpart_document().is_none());
    }
}

/// FR-1041-AC-9: on a partial product the solved values are a lower
/// completion, not the fair value, so they settle no precision budget. `R`
/// with `go` reaching `f`, `g` and `t` with 1/3 each has fair minimum 3/8;
/// `max_states` 3 leaves `t`'s successors unexplored, whose lower completion
/// at `s` is 1/3. Neither `>= 1/3` nor `<= 1/3` is decided by it, and each
/// stops at `max_states`.
#[trace("TC-3150", "FR-1041-AC-9")]
#[test]
fn a_partial_fair_product_settles_no_precision_budget() {
    let world = World::new(&prob_world::fair_retry_weighted(
        1,
        1,
        1,
        "probabilistic PartialMin using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,3) [ eventually holds(w.g) ] }\n\
         probabilistic PartialMax using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability <= rational(1,3) [ eventually holds(w.g) ] }",
    ));
    for claim in ["PartialMin", "PartialMax"] {
        let mut request = world.request(claim, ModelCheckLimits::default());
        request.limits.max_rational_bits = 1;
        request.limits.max_precision_bits = 16;
        request.limits.model.limits.max_states = 3;
        let record = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &Engines::fsl().expect("the linked engines are admitted"),
                vec![exact_probabilistic_item(
                    fsl_foundation::RequestIndex::new(0),
                    request,
                    output_limits.value,
                )],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        assert!(
            matches!(
                record
                    .terminal()
                    .expect("the fair claim settles")
                    .value()
                    .incomplete_cause(),
                Some(IncompleteCause::Stopped { stop })
                    if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                        && stop.bound == Some(3)
            ),
            "{claim}: {record:#?}"
        );
    }
}

#[trace("FR-1041-AC-9", "FR-1042-AC-11", "FR-203-AC-9")]
#[test]
fn ordinary_partial_fair_reachability_keeps_only_a_sound_lower_bound() {
    let world = World::new(&prob_world::fair_retry_weighted(
        1,
        1,
        1,
        "probabilistic Partial using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,4) [ eventually holds(w.g) ] }\n\
         probabilistic NeedsStates using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,3) [ eventually holds(w.g) ] }",
    ));
    for (bits, expected_lower) in [(2, ratio(1, 3)), (1, ratio(21_845, 65_536))] {
        let mut proof = world.request("Partial", ModelCheckLimits::default());
        proof.limits.model.limits.max_states = 3;
        proof.limits.max_rational_bits = bits;
        proof.limits.max_precision_bits = 16;
        let ordinary = settle_fair_request(proof, EvidenceMode::Off);
        let terminal = ordinary.terminal().expect("the fair lower proof settles");
        let TerminalValue::Proved {
            basis:
                ProofBasis::ValueBounds {
                    lower,
                    upper: fsl_replay::ExactBound::Finite(upper),
                    exploration: fsl_replay::BoundsExploration::Partial,
                    entries,
                    ..
                },
            certification: fsl_replay::Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("ordinary fair lower proof: {terminal:?}");
        };
        assert_eq!(lower.value(), &expected_lower);
        assert_eq!(upper.value(), &ratio(1, 1));
        assert_eq!(entries.len(), 1);
        assert!(terminal.exact_certificate_document().is_none());
    }

    let mut stopped = world.request("NeedsStates", ModelCheckLimits::default());
    stopped.limits.model.limits.max_states = 3;
    stopped.limits.max_rational_bits = 1;
    stopped.limits.max_precision_bits = 16;
    let stopped = settle_fair_request(stopped, EvidenceMode::Off);
    assert!(matches!(
        stopped.terminal().expect("the partial item settles").value().incomplete_cause(),
        Some(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                && stop.bound == Some(3)
    ));
}

/// FR-1041-AC-9: past a two-bit budget, `R`'s fair witness (path mass 3/4)
/// is itself past the budget, so the failing claim stops at
/// `max_rational_bits` with no truth value.
#[trace("TC-3150", "FR-1041-AC-9")]
#[test]
fn a_fair_witness_past_the_rational_budget_stops_at_the_budget() {
    let world = World::new(&prob_world::fair_retry(
        "probabilistic RetryStopped using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,2) [ eventually holds(w.g) ] }",
    ));
    let record = settle_with_budget(&world, "RetryStopped", 2);
    assert!(
        matches!(
            record
                .terminal()
                .expect("the fair claim settles")
                .value()
                .incomplete_cause(),
            Some(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::ExactProbMaxRationalBits.setting())
                    && stop.bound == Some(2)
        ),
        "{record:#?}"
    );
    assert!(record.probabilistic_counterexample.is_none());
}

/// FR-1042-AC-35: on a cyclic fair model, `R` with `go` reaching `f`, `g`
/// and `t` with 1/3 each, `t` returning to `s` with 1/3, has fair minimum
/// `x = 1/3 + (1/3)(1/3)x = 3/8` at `s` (two-bit numerator, past a one-bit
/// budget). On the fully built product both `>= 1/3` and `>= 3/8` settle
/// `proved`, `ValueBounds` enclosing 3/8 with the lower end meeting the
/// threshold: the producer's own lower and upper documents are accepted,
/// and a forged `upper` is rejected `RankBroken` at the forged state.
#[trace("TC-3212", "FR-1042-AC-35")]
#[test]
fn a_cyclic_fair_product_proves_value_bounds_past_the_rational_budget() {
    let world = World::new(&prob_world::fair_retry_weighted(
        1,
        1,
        1,
        "probabilistic RetryThird using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,3) [ eventually holds(w.g) ] }\n\
         probabilistic RetryExact using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(3,8) [ eventually holds(w.g) ] }",
    ));
    for (claim, threshold) in [("RetryThird", ratio(1, 3)), ("RetryExact", ratio(3, 8))] {
        for max_states in [4, 100] {
            let mut request = world.request(claim, ModelCheckLimits::default());
            request.limits.max_rational_bits = 1;
            request.limits.max_precision_bits = 16;
            request.limits.model.limits.max_states = max_states;
            let request_limits = request.limits;
            let record = {
                let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                    fsl_analyze::analyze::DeadlineSupply::Unbounded,
                );
                let mut output_admission =
                    crate::analyze_cli_support::output_admission_for_limits(&output_limits);
                let analysis_root = crate::route::TestRoot::new();
                analyze_items(
                    &Engines::fsl().expect("the linked engines are admitted"),
                    vec![exact_probabilistic_item(
                        fsl_foundation::RequestIndex::new(0),
                        request,
                        output_limits.value,
                    )],
                    analysis_root.bounds().cancel(),
                    &analysis_root.exec(),
                    fsl_replay::CertificationPolicy::AdmitAny,
                    &mut output_admission,
                )
                .expect("the declared analysis output allowance admits this request")
            }
            .remove(0);
            let terminal = record.terminal().expect("the fair claim settles");
            let TerminalValue::Proved {
                basis: ProofBasis::ValueBounds { lower, upper, .. },
                ..
            } = terminal.value()
            else {
                panic!("{claim} at {max_states} states: checked bounds enclose 3/8: {record:#?}");
            };
            let fsl_replay::ExactBound::Finite(upper) = upper else {
                panic!("{claim}: a full product has a finite upper end");
            };
            let (lower, upper) = (lower.value(), upper.value());
            assert!(
                !fixture_less(&ratio(3, 8), lower) && !fixture_less(upper, &ratio(3, 8)),
                "{claim}: {lower:?} {upper:?}"
            );
            assert!(!fixture_less(lower, &threshold), "{claim}: {lower:?}");

            // Forged `upper`s, one state at a time. `s` lowered to value and
            // rank 0 still meets `Q_wait(y) <= y`, but `s` lies outside `U`
            // and below 1 and `wait` loops there, so a zero value does not
            // exempt it from progress. `t` with rank 0 keeps its value 1/8
            // and has no successor of smaller rank.
            let emitted: serde_json::Value = serde_json::from_slice(
                terminal
                    .exact_counterpart_document()
                    .expect("upper value-bound document"),
            )
            .expect("canonical JSON");
            let state_of = |value: serde_json::Value| {
                emitted["values"]
                    .as_array()
                    .expect("value rows")
                    .iter()
                    .find(|row| row["value"] == value)
                    .unwrap_or_else(|| panic!("{claim}: a row of value {value}"))["state"]
                    .clone()
            };
            let s = state_of(serde_json::json!({"numerator": "3", "denominator": "8"}));
            let t = state_of(serde_json::json!({"numerator": "1", "denominator": "8"}));
            for (state, lower_value) in [(&s, true), (&t, false)] {
                let mut forged = emitted.clone();
                if lower_value {
                    for row in forged["values"].as_array_mut().expect("value rows") {
                        if &row["state"] == state {
                            row["value"] =
                                serde_json::json!({"numerator": "0", "denominator": "1"});
                        }
                    }
                }
                for row in forged["ranking"]
                    .as_array_mut()
                    .expect("upper ranking rows")
                {
                    if &row["state"] == state {
                        row["rank"] = serde_json::json!(0);
                    }
                }
                let root = crate::route::TestRoot::new();
                let mut exec = root.exec();
                let checked = world
                    .checker()
                    .check_document_as(
                        world.package.checked().probabilistic_model().claims(),
                        &claim_identity(world.claim(claim)).expect("claim identity"),
                        &serde_json::to_vec(&forged).expect("JSON"),
                        fsl_replay::CertificateRole::Counterpart,
                        fsl_replay::ProbabilityDocumentLimits::for_interval(&request_limits),
                        exec.bounds().cancel(),
                    )
                    .expect("the forged upper is checked");
                let ExactProbabilityCertificateCheck::Rejected(rejection) = &checked else {
                    panic!("{claim}: the forged upper is rejected: {checked:?}");
                };
                assert_eq!(rejection.rule, ProbabilityCertificateRule::RankBroken);
                let ProbabilityCertificateLocus::ProductState(at) = &rejection.at else {
                    panic!("{claim}: rejected at a product state: {rejection:?}");
                };
                let forged_key = base64::engine::general_purpose::URL_SAFE_NO_PAD
                    .decode(state.as_str().expect("a base64url product key"))
                    .expect("an unpadded base64url product key");
                assert_eq!(
                    at.as_bytes(),
                    forged_key.as_slice(),
                    "{claim}: rejected at the forged state"
                );
            }
        }
    }
}
