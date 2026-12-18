// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-281-AC-1 and AC-6 (TC-762, TC-763) for EN-5: an unbounded reachability
//! claim compiled from source runs through `analyze_items` on the EN-5
//! adapter, which builds the product, solves it exactly, has the core's
//! checker accept the certificate and only then settles `proved`.
//!
use filament_exact::{Cancel, CancelCause, Integer, LimitKind, Rational};
use fsl_analyze::analyze::{
    analyze_items, exact_probabilistic_item, exact_probabilistic_item_tampered, Engines,
};
use fsl_analyze::analyze::{claim_binding, claim_identity, monitor_context};
#[cfg(feature = "test-support")]
use fsl_analyze::analyze::{
    exact_work_checkpoints, reset_exact_work_checkpoints, ExactWorkCheckpoint, ExactWorkPhase,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{ExplorationLimits, TransitionSystem};
use fsl_foundation::budget::AccountingPolicy;
use fsl_foundation::RequestIndex;
use fsl_replay::settle::TerminalRecordSettlement;
use fsl_replay::InconclusiveCause;
use fsl_replay::ProbabilityCertificateDocument;
use fsl_replay::{CertificateLocus, CertificateRule};
use fsl_replay::{
    Certification, ExactOrBounds, ExactProbabilityCertificateCheck, ExactProbabilityGraphError,
    Extremum, IncompleteCause, ModelCheckLimit, ModelCheckLimits, ProbabilityBoundSide,
    ProbabilityCertificateLocus, ProbabilityCertificateRejection, ProbabilityCertificateRule,
    ProbabilityProductKey, ProofBasis, TerminalRecord, TerminalValue,
};
use ix_trace_rs::trace;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};

use crate::prob_world::{self, World};

mod certificate_boundary_cases;
mod cyclic_state_refutation;
mod fraction_window;
mod measure_profile;
mod outcomes;
mod subject_api;
mod subsystem_refutation;
mod temporal_profile;
mod timed_undefined;

/// `Link` delivers within two attempts: the least delivery probability over
/// every scheduler is 24/25 (send_b twice), the greatest 99/100.
const CLAIMS: &str =
    "probabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin \
     { probability >= 0.95 [ eventually holds(m.delivered) ] }\n\
     probabilistic Unlikely using inf on M over (m: M::Msg) under every scheduler on origin \
     { probability >= 0.97 [ eventually holds(m.delivered) ] }\n";

const WORK_PROOF: &str = "probabilistic WorkProof using ev on M over (c: M::Coin) \
    under Even on origin { probability >= 0.5 [ always[0,0] holds(c.v = 0) ] }";
const WORK_REFUTATION: &str = "probabilistic WorkRefutation using ev on M over (c: M::Coin) \
    under Even on origin { probability >= 0.5 [ always[0,0] holds(c.v = 1) ] }";

/// The base objective of a counterexample-role certificate `doc` rewritten
/// for the claim `claim` of the same model: its targets, event and
/// failures as `doc` states them, the claim's identity and the objective
/// FR-198 fixes for it (a workload has one; every scheduler takes the
/// minimum for `>=` and the maximum for `<=`). Reward bases are not read.
fn reidentified_base(
    doc: &serde_json::Value,
    claim: fsl_replay::ClaimRef<'_>,
) -> ProbabilityCertificateDocument {
    use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine as _};
    use filament_checked::model::probabilistic::Bound;
    use filament_checked::model::probabilistic::ProbForm;
    use filament_checked::model::probabilistic::ProbScheduler;
    let base = &doc["objective"]["base"];
    assert!(
        base.get("reward").is_none(),
        "a reward base is not rewritten"
    );
    let keys = |member: &str| {
        base.get(member)
            .and_then(serde_json::Value::as_array)
            .map(|rows| {
                rows.iter()
                    .map(|row| {
                        fsl_replay::ProbabilityProductKey::from_canonical_bytes(
                            URL_SAFE_NO_PAD.decode(row.as_str().unwrap()).unwrap(),
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default()
    };
    let bound = match &claim.form() {
        ProbForm::Reach { bound, .. }
        | ProbForm::Probability { bound, .. }
        | ProbForm::ExpectedReward { bound, .. } => bound,
        _ => panic!("no subsystem base for this form"),
    };
    let optimization = match (&claim.scheduler(), bound) {
        (ProbScheduler::Workload(_), _) => fsl_replay::ProbabilityObjective::Workload,
        (ProbScheduler::Every, Bound::AtLeast(_)) => fsl_replay::ProbabilityObjective::Minimum,
        (ProbScheduler::Every, Bound::AtMost(_)) => fsl_replay::ProbabilityObjective::Maximum,
    };
    ProbabilityCertificateDocument {
        cyclic_dtmc: base["profile"] == "filament.probability-objective/cyclic-dtmc-eventual/v1",
        identity: claim_identity(claim).unwrap(),
        targets: keys("targets"),
        event: match base.get("event").and_then(serde_json::Value::as_str) {
            Some("until") => Some(fsl_replay::ProbabilityStateEvent::Until),
            Some("always") => Some(fsl_replay::ProbabilityStateEvent::Always),
            _ => None,
        },
        failures: keys("failures"),
        reward: None,
        optimization,
        timed: None,
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    }
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator)).unwrap()
}

fn settle(
    world: &World,
    claim: &str,
    limits: ModelCheckLimits,
) -> fsl_analyze::analyze::AnalyzeRecord {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(RequestIndex::new(0), world.request(claim, limits));
    let mut records = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert_eq!(records.len(), 1);
    records.remove(0)
}

fn settle_with_work(
    world: &World,
    claim: &str,
    work_units: u64,
) -> fsl_analyze::analyze::AnalyzeRecord {
    settle_with_work_under(world, claim, work_units, AccountingPolicy::V1)
}

fn settle_with_work_under(
    world: &World,
    claim: &str,
    work_units: u64,
    policy: AccountingPolicy,
) -> fsl_analyze::analyze::AnalyzeRecord {
    let mut request = world.request(claim, ModelCheckLimits::default());
    request.subject.simulation.limits.meter.work_units = work_units;
    {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().expect("the linked engines are admitted"),
            vec![fsl_analyze::analyze::exact_probabilistic_item_with_policy(
                RequestIndex::new(0), request, policy,
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0)
}

#[cfg(feature = "test-support")]
fn settle_with_work_and_checkpoints(
    world: &World,
    claim: &str,
    work_units: u64,
) -> (
    fsl_analyze::analyze::AnalyzeRecord,
    Vec<ExactWorkCheckpoint>,
) {
    reset_exact_work_checkpoints();
    let record = settle_with_work(world, claim, work_units);
    (record, exact_work_checkpoints())
}

#[cfg(feature = "test-support")]
fn phase_span(checkpoints: &[ExactWorkCheckpoint], phase: ExactWorkPhase) -> (u64, u64) {
    let start = checkpoints
        .iter()
        .find(|checkpoint| checkpoint.phase == phase && !checkpoint.completed)
        .unwrap_or_else(|| panic!("missing start checkpoint for {phase:?}"))
        .consumed;
    let end = checkpoints
        .iter()
        .find(|checkpoint| checkpoint.phase == phase && checkpoint.completed)
        .unwrap_or_else(|| panic!("missing completion checkpoint for {phase:?}"))
        .consumed;
    (start, end)
}

#[cfg(feature = "test-support")]
fn assert_phase_work(
    checkpoints: &[ExactWorkCheckpoint],
    phase: ExactWorkPhase,
    expected_start: u64,
    expected_end: u64,
) {
    assert_eq!(
        phase_span(checkpoints, phase),
        (expected_start, expected_end)
    );
}

#[cfg(feature = "test-support")]
fn assert_phase_starts_without_completing(
    checkpoints: &[ExactWorkCheckpoint],
    phase: ExactWorkPhase,
    expected_start: u64,
) {
    assert!(checkpoints.iter().any(|checkpoint| {
        checkpoint.phase == phase && !checkpoint.completed && checkpoint.consumed == expected_start
    }));
    assert!(!checkpoints
        .iter()
        .any(|checkpoint| checkpoint.phase == phase && checkpoint.completed));
}

#[cfg(feature = "test-support")]
fn assert_work_limit(record: &fsl_analyze::analyze::AnalyzeRecord, bound: u64) {
    assert!(matches!(
        record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::WorkUnits
            },
            value,
            ..
        })) if *value == bound
    ));
}

// Hand-counted fixed work totals from the deterministic Coin charge paths:
// AC-29 P=14,364/Cprod=5,131. Certificate production charges one work unit
// per byte of each model key it encodes, plus one (fsl-replay key.rs
// `budget.work(model_bytes.len() + 1)`), and the Coin model's key text carries
// the read form of its field read. FSpec FR-322-AC-546 spells that read form
// `bare`, which is 4 bytes where the earlier spelling `false` was 5, so the
// key count is 5,130 - 1 = 5,129. FR-203 "Certificate-production charges"
// adds one unit for each state and each document row the bounded document
// takes up: `always[0,0]` decides the initial state, so the product has one
// state and the certificate one row, 5,129 + 1 + 1 = 5,131. AC-30 measures
// the independent check's complete work before testing its cumulative bound;
// AC-31 Wprod=7; AC-32 Wreplay=8;
// Checkpoints verify these AC-29..32 totals. AC-33 instead uses the
// instrumented full-run boundaries its criterion specifies, then independently
// checks the stop phase and native outcome under smaller cumulative grants.
#[cfg(feature = "test-support")]
// QSL-4271 FND-007: 14_364 plus the two GraphExpand units the coin claim's
// property automaton now charges: one at its build and one for the expansion
// of its single (initial) state; a run that expands n states pays 1 + n.
const COIN_PRODUCT_WORK: u64 = 14_366;
#[cfg(feature = "test-support")]
const COIN_CERTIFICATE_PRODUCTION_WORK: u64 = 5_131;
#[cfg(feature = "test-support")]
const COIN_WITNESS_PRODUCTION_WORK: u64 = 7;
#[cfg(feature = "test-support")]
const COIN_WITNESS_REPLAY_WORK: u64 = 8;
#[cfg(feature = "test-support")]
const LINK_PACKAGE_OWNER_REPLAY_WORK: u64 = 51;

/// Product construction, certificate production and independent checking
/// share the item's `accounting.work_units` allowance.
#[cfg(feature = "test-support")]
#[trace("FR-203-AC-29")]
#[test]
fn product_and_certificate_production_share_the_item_remainder() {
    let world = World::new(&prob_world::coin(WORK_PROOF));
    let combined = COIN_PRODUCT_WORK + COIN_CERTIFICATE_PRODUCTION_WORK;
    let isolated_bound = COIN_PRODUCT_WORK.max(COIN_CERTIFICATE_PRODUCTION_WORK);
    let (_, sufficient_checkpoints) =
        settle_with_work_and_checkpoints(&world, "WorkProof", combined);
    assert_phase_work(
        &sufficient_checkpoints,
        ExactWorkPhase::Product,
        0,
        COIN_PRODUCT_WORK,
    );
    assert_phase_work(
        &sufficient_checkpoints,
        ExactWorkPhase::CertificateProduction,
        COIN_PRODUCT_WORK,
        combined,
    );

    let (short, short_checkpoints) =
        settle_with_work_and_checkpoints(&world, "WorkProof", isolated_bound);
    assert!(matches!(
        short.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(
            IncompleteCause::LimitReached { .. }
        ))
    ));
    assert_work_limit(&short, isolated_bound);
    assert!(short.exact_probabilistic.is_none());
    assert!(short.probabilistic_counterexample.is_none());
    assert_phase_starts_without_completing(
        &short_checkpoints,
        ExactWorkPhase::CertificateProduction,
        COIN_PRODUCT_WORK,
    );
    assert!(!short_checkpoints
        .iter()
        .any(|checkpoint| checkpoint.phase == ExactWorkPhase::CertificateCheck));

    let (production_complete, production_checkpoints) =
        settle_with_work_and_checkpoints(&world, "WorkProof", combined);
    assert!(matches!(
        production_complete
            .terminal()
            .map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(
            IncompleteCause::LimitReached { .. }
        ))
    ));
    assert_work_limit(&production_complete, combined);
    assert_phase_work(
        &production_checkpoints,
        ExactWorkPhase::CertificateProduction,
        COIN_PRODUCT_WORK,
        combined,
    );
    assert_phase_starts_without_completing(
        &production_checkpoints,
        ExactWorkPhase::CertificateCheck,
        combined,
    );
}

#[cfg(feature = "test-support")]
#[trace("FR-203-AC-29")]
#[test]
fn v2_certificate_production_uses_the_product_remainder() {
    let world = World::new(&prob_world::coin(WORK_PROOF));
    let run = |bound| {
        reset_exact_work_checkpoints();
        let record = settle_with_work_under(&world, "WorkProof", bound, AccountingPolicy::V2);
        (record, exact_work_checkpoints())
    };
    let (proved, checkpoints) = run(u64::MAX);
    assert!(matches!(
        proved.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Proved { .. })
    ), "{proved:#?}");
    let (_, product) = phase_span(&checkpoints, ExactWorkPhase::Product);
    let (production_start, combined) =
        phase_span(&checkpoints, ExactWorkPhase::CertificateProduction);
    assert_eq!(production_start, product);
    let production = combined - product;
    assert!(product > 0 && production > 0);

    let (short, checkpoints) = run(combined - 1);
    assert_work_limit(&short, combined - 1);
    assert!(short.exact_probabilistic.is_none());
    assert!(short.terminal().unwrap().exact_certificate_document().is_none());
    assert_phase_starts_without_completing(
        &checkpoints, ExactWorkPhase::CertificateProduction, product,
    );
    assert!(!checkpoints.iter().any(|point| point.phase == ExactWorkPhase::CertificateCheck));

    let (_, checkpoints) = run(combined);
    assert_phase_work(&checkpoints, ExactWorkPhase::CertificateProduction, product, combined);
    assert!(checkpoints.iter().any(|point| point.phase == ExactWorkPhase::CertificateCheck
        && !point.completed && point.consumed == combined));
}

/// Certificate checking is the first unpaid phase after product and production.
#[cfg(feature = "test-support")]
#[trace("FR-203-AC-30")]
#[test]
fn certificate_checking_spends_only_the_item_work_remainder() {
    let world = World::new(&prob_world::coin(WORK_PROOF));
    let (complete_record, complete_checkpoints) =
        settle_with_work_and_checkpoints(&world, "WorkProof", u64::MAX);
    let (check_start, total) = phase_span(&complete_checkpoints, ExactWorkPhase::CertificateCheck);
    assert!(total > check_start, "the independent check consumes work");
    assert_phase_work(
        &complete_checkpoints,
        ExactWorkPhase::Product,
        0,
        COIN_PRODUCT_WORK,
    );
    assert_phase_work(
        &complete_checkpoints,
        ExactWorkPhase::CertificateProduction,
        COIN_PRODUCT_WORK,
        COIN_PRODUCT_WORK + COIN_CERTIFICATE_PRODUCTION_WORK,
    );
    assert_phase_work(
        &complete_checkpoints,
        ExactWorkPhase::CertificateCheck,
        COIN_PRODUCT_WORK + COIN_CERTIFICATE_PRODUCTION_WORK,
        total,
    );
    assert!(matches!(
        complete_record.terminal().unwrap().value(),
        TerminalValue::Proved { .. }
    ));
    let (short, checkpoints) = settle_with_work_and_checkpoints(&world, "WorkProof", total - 1);
    assert!(matches!(
        short.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(
            IncompleteCause::LimitReached { .. }
        ))
    ));
    assert_work_limit(&short, total - 1);
    assert!(short.exact_probabilistic.is_none());
    assert!(checkpoints.iter().any(|checkpoint| {
        checkpoint.phase == ExactWorkPhase::CertificateProduction && checkpoint.completed
    }));
    assert_phase_starts_without_completing(
        &checkpoints,
        ExactWorkPhase::CertificateCheck,
        COIN_PRODUCT_WORK + COIN_CERTIFICATE_PRODUCTION_WORK,
    );

    let sufficient = settle_with_work(&world, "WorkProof", total);
    assert!(matches!(
        sufficient.terminal().unwrap().value(),
        TerminalValue::Proved { .. }
    ));
}

/// Witness construction and independent replay use the same item work prefix.
#[cfg(feature = "test-support")]
#[trace("FR-203-AC-31")]
#[test]
fn witness_production_spends_the_remainder_after_product_work() {
    let world = World::new(&prob_world::coin(WORK_REFUTATION));
    let product = COIN_PRODUCT_WORK;
    let production = COIN_WITNESS_PRODUCTION_WORK;
    let bound = product.max(production);

    let (short, short_checkpoints) =
        settle_with_work_and_checkpoints(&world, "WorkRefutation", bound);
    assert!(matches!(
        short.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(
            IncompleteCause::LimitReached { .. }
        ))
    ));
    assert_work_limit(&short, bound);
    assert!(short.probabilistic_counterexample.is_none());
    assert!(short.exact_probabilistic.is_none());
    assert_phase_starts_without_completing(
        &short_checkpoints,
        ExactWorkPhase::WitnessProduction,
        product,
    );
    assert!(!short_checkpoints
        .iter()
        .any(|checkpoint| checkpoint.phase == ExactWorkPhase::WitnessReplay));

    let (production_complete, production_checkpoints) =
        settle_with_work_and_checkpoints(&world, "WorkRefutation", product + production);
    assert!(matches!(
        production_complete
            .terminal()
            .map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(
            IncompleteCause::LimitReached { .. }
        ))
    ));
    assert_work_limit(&production_complete, product + production);
    assert_phase_work(
        &production_checkpoints,
        ExactWorkPhase::WitnessProduction,
        product,
        product + production,
    );
    assert_phase_starts_without_completing(
        &production_checkpoints,
        ExactWorkPhase::WitnessReplay,
        product + production,
    );
}

/// Independent replay cannot accept a witness after the item allowance is spent.
#[cfg(feature = "test-support")]
#[trace("FR-203-AC-32")]
#[test]
fn witness_replay_spends_the_remainder_after_production() {
    let world = World::new(&prob_world::coin(WORK_REFUTATION));
    let production_end = COIN_PRODUCT_WORK + COIN_WITNESS_PRODUCTION_WORK;
    let replay_total = production_end + COIN_WITNESS_REPLAY_WORK;
    let (_, sufficient_checkpoints) =
        settle_with_work_and_checkpoints(&world, "WorkRefutation", replay_total);
    assert_phase_work(
        &sufficient_checkpoints,
        ExactWorkPhase::Product,
        0,
        COIN_PRODUCT_WORK,
    );
    assert_phase_work(
        &sufficient_checkpoints,
        ExactWorkPhase::WitnessProduction,
        COIN_PRODUCT_WORK,
        production_end,
    );
    assert_phase_work(
        &sufficient_checkpoints,
        ExactWorkPhase::WitnessReplay,
        production_end,
        replay_total,
    );
    let (short, checkpoints) =
        settle_with_work_and_checkpoints(&world, "WorkRefutation", replay_total - 1);
    assert!(matches!(
        short.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(
            IncompleteCause::LimitReached { .. }
        ))
    ));
    assert_work_limit(&short, replay_total - 1);
    assert!(short.probabilistic_counterexample.is_none());
    assert!(checkpoints.iter().any(|checkpoint| {
        checkpoint.phase == ExactWorkPhase::WitnessProduction && checkpoint.completed
    }));
    assert_phase_starts_without_completing(
        &checkpoints,
        ExactWorkPhase::WitnessReplay,
        production_end,
    );

    let complete_record = settle_with_work(&world, "WorkRefutation", replay_total);
    assert!(matches!(
        complete_record.terminal().unwrap().value(),
        TerminalValue::Refuted
    ));
    assert!(complete_record.probabilistic_counterexample.is_some());

    // The analyzer's source and package-owner branches call distinct replay
    // entry points. Exercise package-owner replay separately with a checked
    // Link witness; the exact Coin fixture above remains the phase oracle.
    let package_claim = "probabilistic PackageRefuted using inf on M over (m: M::Msg) \
        under Even on origin { probability >= 0.99 [ eventually holds(m.delivered) ] }";
    let package_world = World::new(&prob_world::link(package_claim));
    let package_record = settle(
        &package_world,
        "PackageRefuted",
        ModelCheckLimits::default(),
    );
    assert!(matches!(
        package_record.terminal().unwrap().value(),
        TerminalValue::Refuted
    ));
    let package_counterexample = package_record
        .probabilistic_counterexample
        .as_ref()
        .expect("source route produces the Link counterexample");
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package::{BarePackage, BareSupply};

    let simulation = package_world.subject().simulation;
    let emission = fsl_package::emit(
        &package_world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the checked Link package emits");
    let package_limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        simulation.packages,
        package_limits,
    )
    .expect("the emitted package admits");
    let mut join_budget = package_limits.native_join_limits().budget();
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut join_budget)
        .expect("the emitted identities join");
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut join_budget)
        .expect("the emitted equality witness joins");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut join_budget,
        )
        .expect("the package's owner supply joins");
    let owner = PackageModelInput::of(&bare, simulation.packages, simulation.limits.normalization)
        .expect("the package owner admits");
    let package_subject = fsl_replay::ProbabilityCheckSubject::from_package(
        &owner,
        package_world.subject_input(),
        &Cancel::new(),
    )
    .expect("the owner-backed Link system admits");
    let item = &package_counterexample.evidence().item;
    let limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
    let replay_at = |work_units| {
        let mut accounting = prob_world::UNLIMITED;
        accounting.work_units = work_units;
        let work = filament_exact::WorkScope::new(accounting);
        let result = package_subject.replay_witness_with_work_scope(
            item,
            package_counterexample.evidence(),
            &limits,
            &Cancel::new(),
            Some(&work),
        );
        (result, work.consumed_work())
    };
    let (package_replay, package_work) = replay_at(LINK_PACKAGE_OWNER_REPLAY_WORK);
    assert!(matches!(
        package_replay,
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
    ));
    assert_eq!(package_work, LINK_PACKAGE_OWNER_REPLAY_WORK);
    let (package_short, _) = replay_at(LINK_PACKAGE_OWNER_REPLAY_WORK - 1);
    let Err(fsl_replay::ProbabilityWitnessError::Build(issue)) = package_short else {
        panic!("the package-owner replay stops without returning a token");
    };
    let fsl_replay::ExactProbBuildIssue::Predicate(
        fsl_eval::simulation::model::ClauseOutcome::Incomplete(incomplete),
    ) = *issue
    else {
        panic!("the package-owner replay preserves the work-limit fault");
    };
    assert_eq!(incomplete.limit_kind, LimitKind::WorkUnits);
    assert_eq!(incomplete.limit, LINK_PACKAGE_OWNER_REPLAY_WORK - 1);
    assert_eq!(incomplete.consumed, LINK_PACKAGE_OWNER_REPLAY_WORK - 1);
}

/// Undefined-path re-exploration continues after product construction has
/// spent part of the item allowance.
#[cfg(feature = "test-support")]
#[trace("FR-203-AC-33", "FR-196-AC-5")]
#[test]
fn undefined_reexploration_spends_the_remaining_item_work() {
    let claim = "probabilistic Dropped using ev on M over (c: M::Coin) under Even on origin \
        { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    let world = World::new(&prob_world::coin(claim));
    let (generous, checkpoints) = settle_with_work_and_checkpoints(&world, "Dropped", 1 << 24);
    assert!(matches!(
        generous.terminal().unwrap().value(),
        TerminalValue::Refuted
    ));
    let spans = [
        ExactWorkPhase::ProofOnlyBuild,
        ExactWorkPhase::UndefinedReexploration,
        ExactWorkPhase::UndefinedMaterialization,
        ExactWorkPhase::UndefinedReplay,
    ]
    .map(|phase| {
        let (start, end) = phase_span(&checkpoints, phase);
        (phase, start, end)
    });
    let mut previous = 0;
    for (phase, start, end) in spans {
        assert_eq!(start, previous, "{phase:?} preserves its consumed prefix");
        assert!(end > start, "{phase:?} spends actual shared work");
        previous = end;
    }
    assert!(
        spans[2].2 - spans[2].1 > 2,
        "materialization pays its original predicate/actions, beyond one entry and one step charge"
    );

    // Recorded boundaries choose the input grants. The independent oracle is
    // the exact unpaid phase/cause and absence of a verdict, not an equality
    // to a fixed byte-dependent work price.
    for (index, (phase, start, end)) in spans.iter().copied().enumerate() {
        let bound = end.checked_sub(1).expect("positive phase work");
        let (short, short_checkpoints) = settle_with_work_and_checkpoints(&world, "Dropped", bound);
        assert_work_limit(&short, bound);
        assert!(short.probabilistic_counterexample.is_none(), "{phase:?}");
        assert!(short.exact_probabilistic.is_none(), "{phase:?}");
        for (previous, start, end) in spans[..index].iter().copied() {
            assert_phase_work(&short_checkpoints, previous, start, end);
        }
        assert_phase_starts_without_completing(&short_checkpoints, phase, start);
        for (later, _, _) in &spans[index + 1..] {
            assert!(!short_checkpoints.iter().any(|entry| entry.phase == *later));
        }
    }

    let proof_only = spans[0].2;
    let reexplore_bound = spans[1].2;
    let (reexplored, reexplored_checkpoints) =
        settle_with_work_and_checkpoints(&world, "Dropped", reexplore_bound);
    assert!(matches!(
        reexplored.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(
            IncompleteCause::LimitReached { .. }
        ))
    ));
    assert_work_limit(&reexplored, reexplore_bound);
    assert_phase_work(
        &reexplored_checkpoints,
        ExactWorkPhase::UndefinedReexploration,
        proof_only,
        reexplore_bound,
    );
    assert_phase_starts_without_completing(
        &reexplored_checkpoints,
        ExactWorkPhase::UndefinedMaterialization,
        reexplore_bound,
    );

    let full = spans[3].2;
    let complete_record = settle_with_work(&world, "Dropped", full);
    assert!(matches!(
        complete_record.terminal().unwrap().value(),
        TerminalValue::Refuted
    ));
    let undefined = complete_record
        .probabilistic_counterexample
        .as_ref()
        .and_then(|counterexample| counterexample.undefined())
        .expect("the complete item carries replayed undefined evidence");
    assert_eq!(undefined.evaluation.site.position, 1);
    assert!(matches!(
        &undefined.evaluation.cause,
        fsl_eval::temporal::UndefinedCause::Family(record)
            if record.reason == filament_semantic_value::catalog::UndefinedReason::AbsentKey
    ));
}

/// Equality at the exact reachability threshold proves with the checked
/// EN-5 basis; increasing only that threshold refutes instead of certifying.
#[trace("FR-290-AC-1")]
#[test]
fn exact_threshold_equality_is_certified_but_a_stricter_threshold_is_refuted() {
    let claims =
        "probabilistic AtBound using inf on M over (m: M::Msg) under every scheduler on origin \
        { probability >= 0.96 [ eventually holds(m.delivered) ] }\n\
        probabilistic AboveBound using inf on M over (m: M::Msg) under every scheduler on origin \
        { probability >= 0.9601 [ eventually holds(m.delivered) ] }\n";
    let world = World::new(&prob_world::link(claims));
    let at = settle(&world, "AtBound", ModelCheckLimits::default());
    let terminal = at.terminal().expect("the admitted claim settles");
    assert_eq!(terminal.backend().map(|id| id.as_str()), Some("en-5"));
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        certification: Certification::Certified,
    } = terminal.value()
    else {
        panic!(
            "the exact inclusive bound must prove: {:?}",
            terminal.value()
        );
    };
    assert_eq!(value.value(), &ratio(24, 25));
    assert_eq!(
        at.exact_probabilistic
            .as_ref()
            .expect("checked evidence")
            .value,
        ratio(24, 25)
    );

    let above = settle(&world, "AboveBound", ModelCheckLimits::default());
    assert!(matches!(
        above.terminal().expect("a terminal record").value(),
        TerminalValue::Refuted
    ));
    assert!(
        above.exact_probabilistic.is_none(),
        "a refutation is not a certified proof"
    );
    assert!(
        above.probabilistic_counterexample.is_some(),
        "the strict bound needs replayed evidence"
    );
}

#[trace("TC-762", "FR-281-AC-1")]
#[trace("TC-636", "FR-201-AC-1")]
#[test]
fn a_reachability_bound_that_holds_settles_proved_with_the_checked_certificate() {
    let world = World::new(&prob_world::link(CLAIMS));
    let record = settle(&world, "Likely", ModelCheckLimits::default());
    let terminal = record.terminal().expect("a terminal record");
    assert_eq!(terminal.backend().map(|b| b.as_str()), Some("en-5"));
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, entries, .. },
        certification,
    } = terminal.value()
    else {
        panic!("expected proved, got {:?}", terminal.value());
    };
    assert_eq!(*certification, Certification::Certified);
    assert_eq!(value.value(), &ratio(24, 25));
    let [entry] = entries.as_slice() else {
        panic!("one entry");
    };
    assert_eq!(entry.extremum, Some(Extremum::Min));
    let binding = entry.binding.as_ref().expect("the claim's one instance");
    assert_eq!(binding.object().as_str(), "m");
    assert!(
        matches!(&entry.value, ExactOrBounds::Exact { value } if value.value() == &ratio(24, 25))
    );

    let evidence = record
        .exact_probabilistic
        .as_ref()
        .expect("the record carries the accepted certificate");
    assert_eq!(evidence.value, ratio(24, 25));
    assert_eq!(evidence.side, ProbabilityBoundSide::AtLeast);
    // Link has five reachable states: the start, delivered by either send,
    // one loss, two losses.
    assert!(evidence.certificate.values.len() >= 4);
    assert!(evidence
        .certificate
        .values
        .iter()
        .any(|entry| entry.value == ratio(24, 25)));
}

/// A product `max_states` cut short whose explored prefix settles nothing
/// stops at that budget on the measure and long-run routes too: only a lower
/// proof settles a partial product (FSpec FR-411 "Evidence on a partial
/// product"), and these forms have none here.
#[trace("TC-638", "FR-203-AC-2")]
#[test]
fn a_partial_product_that_settles_nothing_stops_at_the_state_budget() {
    let link = World::new(&prob_world::link(
        "probabilistic Compared using ev on M over (m: M::Msg) under Even on origin \
         { probability >= 0.5 [ steps from holds(true) until holds(m.delivered) within 2 <= 2 ] }\n\
         probabilistic Mean using ev on M over (m: M::Msg) under Even on origin \
         { mean of (fraction holds(m.delivered) over [0, 2]) >= 0.1 }\n",
    ));
    let service = World::new(&prob_world::service(
        "probabilistic Weighted using inf on M over (s: M::Server) under Steady on origin \
         { long_run_fraction holds(s.phase = 0) >= rational(1,2) }\n\
         probabilistic Every using inf on M over (s: M::Server) under every scheduler on origin \
         { long_run_fraction holds(s.phase = 0) >= rational(1,2) }",
    ));
    let mut wrong = Vec::new();
    for (world, claim) in [
        (&link, "Compared"),
        (&link, "Mean"),
        (&service, "Weighted"),
        (&service, "Every"),
    ] {
        let record = settle(
            world,
            claim,
            ModelCheckLimits {
                limits: ExplorationLimits::default().with_max_states(1),
                ..ModelCheckLimits::default()
            },
        );
        if !matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: 1,
                required: None,
            }))
        ) {
            wrong.push(format!("{claim}: {:?}", record.settlement));
        }
        assert!(record.exact_probabilistic.is_none(), "{claim}");
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[trace("TC-763", "FR-281-AC-6")]
#[test]
fn a_state_budget_of_one_settles_incomplete() {
    let world = World::new(&prob_world::link(CLAIMS));
    let limits = ModelCheckLimits {
        limits: ExplorationLimits::default().with_max_states(1),
        ..ModelCheckLimits::default()
    };
    let record = settle(&world, "Likely", limits);
    let terminal = record.terminal().expect("a terminal record");
    assert_eq!(terminal.backend().map(|b| b.as_str()), Some("en-5"));
    assert!(matches!(
        terminal.value(),
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::ExactProbMaxStates,
            value: 1,
            required: None,
        })
    ));
    assert!(record.exact_probabilistic.is_none());
}

#[trace("TC-763", "FR-203-AC-2")]
#[test]
fn cancellation_at_the_checker_acceptance_boundary_settles_incomplete_without_evidence() {
    let world = World::new(&prob_world::link(CLAIMS));
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let run = |cancel: &Cancel| {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            RequestIndex::new(0),
            world.request("Likely", ModelCheckLimits::default()),
        );
        {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![item],
                cancel,
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0)
    };
    let live = Cancel::new();
    let _counting = live.count_charges();
    let completed = run(&live);
    assert!(
        completed.exact_probabilistic.is_some(),
        "the positive control must prove the claim"
    );
    let final_poll = live.charges();
    assert!(final_poll > 0);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let polls = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if seen.fetch_add(1, Ordering::Relaxed) + 1 == final_poll {
                weak.upgrade()
                    .expect("the run owns the slot")
                    .get()
                    .expect("the slot is initialized")
                    .cancel(cause);
            }
        });
        slot.set(cancel.clone())
            .expect("the slot is initialized once");
        let record = run(&cancel);
        assert_eq!(polls.load(Ordering::Relaxed), final_poll);
        assert!(
            matches!(record.terminal().expect("a terminal record").value(),
            TerminalValue::Incomplete(IncompleteCause::Cancelled { source }) if *source == cause)
        );
        assert!(
            record.exact_probabilistic.is_none(),
            "a cancelled checker cannot provide proof evidence"
        );
    }
}

#[trace("TC-763", "FR-203-AC-2")]
#[test]
fn cancelling_after_the_solver_finishes_is_observed_by_the_independent_checker() {
    use std::cell::Cell;

    let world = World::new(&prob_world::link(CLAIMS));
    let engines = Engines::fsl().expect("the linked engines are admitted");
    for source in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        let reached_checker = Cell::new(false);
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item_tampered(
            RequestIndex::new(0),
            world.request("Likely", ModelCheckLimits::default()),
            |_| {
                reached_checker.set(true);
                cancel.cancel(source);
            },
        );
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![item],
                &cancel,
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        assert!(
            reached_checker.get(),
            "the solver must finish before cancellation"
        );
        assert!(
            matches!(record.terminal().expect("a terminal record").value(),
            TerminalValue::Incomplete(IncompleteCause::Cancelled { source: actual }) if *actual == source)
        );
        assert!(
            record.exact_probabilistic.is_none(),
            "checker cancellation cannot certify the solver output"
        );
    }
}

#[trace("TC-762", "FR-281-AC-1")]
#[test]
fn a_missed_bound_is_refuted_only_with_replayed_nonreach_evidence() {
    let world = World::new(&prob_world::link(CLAIMS));
    let record = settle(&world, "Unlikely", ModelCheckLimits::default());
    assert!(record.exact_probabilistic.is_none());
    assert!(matches!(
        record.terminal().unwrap().value(),
        TerminalValue::Refuted
    ));
    assert!(record.probabilistic_counterexample.is_some());
}

/// Altering one terminal value retains the checker's rejection and full locus.
#[trace("TC-763", "FR-281-AC-4", "FR-203-AC-3", "FR-201-AC-6")]
#[trace("TC-636", "FR-201-AC-1")]
#[test]
fn a_rejected_certificate_never_settles_proved() {
    let world = World::new(&prob_world::link(CLAIMS));
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item_tampered(
        RequestIndex::new(0),
        world.request("Likely", ModelCheckLimits::default()),
        |certificate| {
            certificate
                .values
                .iter_mut()
                .find(|entry| entry.value == ratio(0, 1))
                .expect("the two-loss state")
                .value = ratio(1, 1);
        },
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = {
        analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(record.exact_probabilistic.is_none());
    let terminal = record.terminal().expect("a terminal record");
    assert!(record.probabilistic_counterexample.is_none());
    let outcome =
        fsl_replay::OutcomeItem::wire_from_terminal_using(terminal, &mut output_admission)
            .expect("the inconclusive outcome serializes");
    assert_eq!(outcome["result"], "inconclusive");
    assert!(outcome.get("measured").is_none(), "{outcome}");
    let system = ModelSystem::new(world.subject().simulation).expect("the model admits");
    let binding = claim_binding(&system, world.claim("Likely"))
        .unwrap()
        .unwrap();
    let accepted = settle(&world, "Likely", ModelCheckLimits::default());
    let certificate = &accepted.exact_probabilistic.as_ref().unwrap().certificate;
    // The altered terminal row and its one-attempt predecessor both fail
    // their one-step equations; the contract reports the first canonical key.
    let expected = certificate
        .values
        .iter()
        .filter(|entry| entry.value == ratio(0, 1) || entry.value == ratio(4, 5))
        .min_by(|left, right| left.state.cmp(&right.state))
        .expect("the first failing one-step equation")
        .state
        .clone();
    assert!(matches!(
        terminal.value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at })
            if *rule == CertificateRule::InequalityFails
                && matches!(at.as_locus(), CertificateLocus::ProbabilityProductState(key) if key == &expected)
    ));
    let locus = CertificateLocus::ProbabilityProductState(expected.clone());
    let wire = serde_json::to_value(&locus).unwrap();
    // Encode the complete canonical octets independently of the locus serializer.
    use base64::Engine as _;
    let expected_wire =
        base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(expected.as_bytes());
    assert_eq!(wire, serde_json::json!({"product_key": expected_wire}));
    let outcome =
        fsl_replay::OutcomeItem::wire_from_terminal_using(terminal, &mut output_admission).unwrap();
    assert_eq!(outcome["result"], "inconclusive");
    assert_eq!(
        outcome["cause"],
        serde_json::json!({
            "kind": "certificate-rejected", "rule": "inequality-fails", "at": wire
        })
    );
    assert!(String::from_utf8(expected.as_bytes().to_vec())
        .unwrap()
        .contains(&binding.instance.key));
}

#[trace("TC-763", "FR-281-AC-4", "FR-203-AC-3", "FSpec-FR-331-AC-25")]
#[test]
fn a_malformed_probability_certificate_settles_a_typed_rejection() {
    let world = World::new(&prob_world::link(CLAIMS));
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item_tampered(
        RequestIndex::new(0),
        world.request("Likely", ModelCheckLimits::default()),
        |certificate| {
            let omitted = certificate
                .values
                .iter()
                .position(|row| row.value == ratio(4, 5))
                .expect("a noninitial reachable state");
            certificate.values.remove(omitted);
        },
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = {
        analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(matches!(
        record.terminal().expect("a terminal record").value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at })
            if *rule == CertificateRule::Malformed
                && matches!(at.as_locus(), CertificateLocus::CertificateMember(fsl_replay::CertificateMember::Values))
    ));
    assert!(record.exact_probabilistic.is_none());
    assert!(record.probabilistic_counterexample.is_none());
    let terminal = record.terminal().unwrap();
    assert!(terminal.exact_certificate_document().is_none());
    let outcome =
        fsl_replay::OutcomeItem::wire_from_terminal_using(terminal, &mut output_admission).unwrap();
    assert_eq!(outcome["result"], "inconclusive");
    assert_eq!(
        outcome["cause"],
        serde_json::json!({
            "kind": "certificate-rejected", "rule": "malformed", "at": {"member": "values"}
        })
    );
}

#[trace("TC-636", "FSpec-FR-331-AC-25")]
#[test]
fn unsorted_reachable_typed_values_reject_at_the_values_member() {
    let world = World::new(&prob_world::link(CLAIMS));
    let baseline = settle(&world, "Likely", ModelCheckLimits::default());
    let mut certificate = baseline
        .exact_probabilistic
        .as_ref()
        .unwrap()
        .certificate
        .clone();
    assert!(certificate.values.len() > 1);
    let subject = world.checker();
    let item = claim_identity(world.claim("Likely")).unwrap();
    let check = |certificate: &fsl_replay::ExactProbabilityCertificate| {
        subject
            .check_exact_reachability(
                world.package.checked().probabilistic_model().claims(),
                &item,
                certificate,
                128,
                1024,
                &Cancel::new(),
            )
            .unwrap()
    };
    assert!(matches!(
        check(&certificate),
        ExactProbabilityCertificateCheck::Accepted(_)
    ));
    certificate.values.reverse();
    assert_eq!(
        check(&certificate),
        ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::Malformed,
            at: ProbabilityCertificateLocus::Member("values"),
        })
    );
}

#[trace("TC-764", "FR-201-AC-9", "FR-201-AC-10", "FSpec-FR-331-AC-25")]
#[test]
fn missing_document_values_reject_but_identity_and_objective_mismatches_refuse() {
    let world = World::new(&prob_world::link(CLAIMS));
    let baseline = settle(&world, "Likely", ModelCheckLimits::default());
    let bytes = baseline
        .terminal()
        .unwrap()
        .exact_certificate_document()
        .unwrap();
    let original: serde_json::Value = serde_json::from_slice(bytes).unwrap();
    let subject = world.checker();
    let item = claim_identity(world.claim("Likely")).unwrap();
    let check = |bytes: &[u8]| {
        subject.check_document(
            world.package.checked().probabilistic_model().claims(),
            &item,
            bytes,
            fsl_replay::ProbabilityDocumentLimits {
                bytes: 1_000_000,
                storage_bytes: 8_000_000,
                states: 128,
                edges: 1024,
                scalar_bits: 128,
                accounting: fsl_replay::AccountingLimits::default().0,
            },
            &Cancel::new(),
        )
    };
    assert!(matches!(
        check(bytes),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
    for duplicate in [false, true] {
        let mut malformed = original.clone();
        let rows = malformed["values"].as_array_mut().unwrap();
        if duplicate {
            rows.insert(1, rows[0].clone());
        } else {
            rows.reverse();
        }
        assert!(
            matches!(
                check(&serde_json::to_vec(&malformed).unwrap()),
                Err(fsl_replay::ProbabilityDocumentError::Malformed)
            ),
            "duplicate/out-of-order byte rows remain document admission errors"
        );
    }
    let mut missing = original.clone();
    let rows = missing["values"].as_array_mut().unwrap();
    let omitted = rows
        .iter()
        .position(|row| {
            row["value"]
                == serde_json::json!({
                    "numerator": "4", "denominator": "5"
                })
        })
        .expect("a noninitial reachable state");
    rows.remove(omitted);
    assert_eq!(missing["ranking"], original["ranking"]);
    assert_eq!(
        check(&serde_json::to_vec(&missing).unwrap()).unwrap(),
        ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::Malformed,
            at: ProbabilityCertificateLocus::Member("values"),
        })
    );
    let mut identity = original.clone();
    identity["identity"]["ordinal"] = serde_json::json!(1);
    assert!(matches!(
        check(&serde_json::to_vec(&identity).unwrap()),
        Err(fsl_replay::ProbabilityDocumentError::IdentityMismatch)
    ));
    let mut objective = original;
    objective["objective"]["optimization"] = serde_json::json!("maximum");
    assert!(matches!(
        check(&serde_json::to_vec(&objective).unwrap()),
        Err(fsl_replay::ProbabilityDocumentError::ObjectiveMismatch)
    ));
}

#[trace("TC-764", "FR-201-AC-11", "FR-282-AC-12")]
#[test]
fn analyzer_document_budgets_preserve_stage_specific_stops_without_certification() {
    use std::sync::atomic::AtomicBool;
    let world = World::new(&prob_world::link(CLAIMS));
    let engines = Engines::fsl().unwrap();
    let baseline = settle(&world, "Likely", ModelCheckLimits::default());
    assert!(!baseline
        .terminal()
        .unwrap()
        .exact_certificate_document()
        .unwrap()
        .is_empty());
    for storage in [false, true] {
        let mut request = world.request("Likely", ModelCheckLimits::default());
        if storage {
            request.limits.document.storage_bytes = 0;
        } else {
            request.limits.document.bytes = 0;
        }
        let reached_candidate = Arc::new(AtomicBool::new(false));
        let observed = Arc::clone(&reached_candidate);
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item_tampered(RequestIndex::new(0), request, move |_| {
            observed.store(true, Ordering::Relaxed);
        });
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        assert_eq!(
            reached_candidate.load(Ordering::Relaxed),
            !storage,
            "zero output bytes must reach a candidate; zero working storage must stop before one exists"
        );
        let expected = if storage {
            ModelCheckLimit::CertificateMaxWorkingBytes
        } else {
            ModelCheckLimit::CertificateMaxBytes
        };
        assert!(matches!(record.terminal().unwrap().value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached { limit, value: 0, required: None })
                if *limit == expected));
        assert_eq!(
            expected.setting(),
            if storage {
                "certificate_check.max_working_bytes"
            } else {
                "certificate_check.max_certificate_bytes"
            }
        );
        assert!(record.terminal().unwrap().exact_certificate().is_none());
        assert!(record
            .terminal()
            .unwrap()
            .exact_certificate_document()
            .is_none());
        assert!(record.exact_probabilistic.is_none());
    }
}

#[test]
fn the_bound_reference_is_part_of_the_product_key() {
    let world = World::new(&prob_world::link(CLAIMS));
    let system = ModelSystem::new(world.subject().simulation).expect("the model admits");
    let binding = claim_binding(&system, world.claim("Likely"))
        .expect("one instance")
        .expect("the claim has an over");
    let model = system
        .state_key(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("the owner encodes its initial state")
        .0;
    let bound =
        fsl_replay::model_state_product_key(Some(&binding.reference), &model).expect("encodes");
    let unbound = fsl_replay::model_state_product_key(None, &model).expect("encodes");
    assert_ne!(bound, unbound);
    let text = String::from_utf8(bound.as_bytes().to_vec()).expect("JSON text");
    assert!(
        text.contains("object_type") && text.contains("universe"),
        "{text}"
    );
}

#[test]
fn several_instances_are_an_unsupported_binding() {
    let world = World::with_objects(&prob_world::link(CLAIMS), &["m", "n"]);
    let system = ModelSystem::new(world.subject().simulation).expect("the model admits");
    assert!(matches!(
        claim_binding(&system, world.claim("Likely")),
        Err(ExactProbabilityGraphError::UnsupportedBinding)
    ));
}

#[test]
fn a_rejected_check_builds_no_proved_record() {
    let rejected = ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
        rule: ProbabilityCertificateRule::InequalityFails,
        at: ProbabilityCertificateLocus::Member("values"),
    });
    assert!(TerminalRecord::proved_by_exact_certificate(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-5"),
        &rejected,
        None,
        None,
    )
    .is_none());
}

/// FR-203-AC-1 (TC-638): ADR-028 §15.2's `P95` at `5` (the integer
/// `duration` reward) with no confidence parameters settles `proved` with
/// `ExactValue{24233/25000}`, certified, with one entry; §15.4's `Unlikely`
/// settles `refuted` after replay.
#[trace("TC-638", "FR-203-AC-1")]
#[test]
fn p95_settles_proved_with_its_exact_value() {
    let claim = "probabilistic P95 using ev on M over (s: M::Server) under Steady on origin \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 5 }\n";
    let world = World::new(&prob_world::service(claim));
    let record = settle(&world, "P95", ModelCheckLimits::default());
    let terminal = record.terminal().expect("a terminal record");
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, entries, .. },
        certification,
    } = terminal.value()
    else {
        panic!("expected proved, got {:?}", terminal.value());
    };
    assert_eq!(*certification, Certification::Certified);
    assert_eq!(value.value(), &ratio(24233, 25000));
    assert_eq!(entries.len(), 1);

    let world = World::new(&prob_world::link(CLAIMS));
    let record = settle(&world, "Unlikely", ModelCheckLimits::default());
    assert!(matches!(
        record.terminal().unwrap().value(),
        TerminalValue::Refuted
    ));
}

/// FR-203-AC-5 (TC-641): FR-196-AC-5's `Coin` refutation, a claim read
/// undefined (`absent-key`) at a state of positive probability, settles
/// `refuted` with its replayed undefined path, whatever the threshold.
#[trace(
    "TC-641",
    "FR-203-AC-5",
    "TC-3153",
    "FR-202-AC-5",
    "FR-202-AC-24",
    "FSpec-FR-411-AC-12",
    "FSpec-FR-413-AC-7",
    "FSpec-FR-413-AC-11"
)]
#[test]
fn an_undefined_evaluation_settles_refuted_whatever_the_threshold() {
    for threshold in ["0.5", "0.01"] {
        let claim = format!(
            "probabilistic Dropped using ev on M over (c: M::Coin) under Even on origin \
             {{ probability >= {threshold} [ always[0,3] holds(c.v = 0) ] }}"
        );
        let world = World::new(&prob_world::coin(&claim));
        let record = settle(&world, "Dropped", ModelCheckLimits::default());
        assert!(
            matches!(record.terminal().unwrap().value(), TerminalValue::Refuted),
            "{threshold}"
        );
        let counterexample = record
            .probabilistic_counterexample
            .as_ref()
            .expect("the replayed undefined path");
        let undefined = counterexample.undefined().expect("undefined evidence");
        assert_eq!(undefined.evaluation.site.position, 1);
        assert_eq!(undefined.path.paths[0].steps.len(), 1);
        assert_eq!(
            counterexample.mass().expect("replayed path-set mass"),
            &ratio(1, 2)
        );
        assert_eq!(
            counterexample.wire.as_ref().unwrap()["evidence"]["undefined"]["cause"],
            "absent-key"
        );
    }
}

pub(crate) fn undefined_evidence(
    world: &World,
    claim: &str,
) -> fsl_replay::ProbabilityUndefinedWitness {
    let record = settle(world, claim, ModelCheckLimits::default());
    assert!(matches!(
        record.terminal().expect("terminal").value(),
        TerminalValue::Refuted
    ));
    let found = record
        .probabilistic_counterexample
        .expect("reproduced evidence");
    assert_eq!(
        found.wire.as_ref().expect("wire")["evidence"]["type"],
        "undefined-path"
    );
    use base64::Engine;
    let witness = found.found.undefined().expect("undefined token");
    assert_eq!(
        found.wire.as_ref().unwrap()["evidence"]["undefined"]["where"]["product_state"]["key"],
        base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(witness.product_state.as_bytes())
    );
    witness.clone()
}

/// An on-each undefined read has no path-set mass to report.
#[trace("FR-875-AC-9")]
#[test]
fn probabilistic_on_each_undefined_reproduction_has_no_path_set_mass() {
    use fsl_replay::ProbabilityWitnessReplay;

    let claim = "function q using v(x: Integer): Integer pure { 1 div x }\n\
        probabilistic Open using inf on M under Even \
        on each (k: M::Msg) when (q(k.attempts) > 0) \
        { probability >= rational(9, 10) [ eventually holds(k.delivered) ] }";
    let world = World::new_with_mode(
        &prob_world::link(claim),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let witness = undefined_evidence(&world, "Open");
    let subject = world.checker();
    let limits = world.request("Open", ModelCheckLimits::default()).limits;
    let replayed = subject
        .replay_undefined(&witness.path.item, &witness, &limits, &Cancel::new())
        .expect("the checked subject reproduces the on-each undefined read");
    let ProbabilityWitnessReplay::Reproduced(token) = replayed else {
        panic!("the on-each undefined read reproduces: {replayed:?}");
    };
    assert!(token.undefined().is_some());
    assert!(
        token.mass().is_none(),
        "undefined evidence has no path-set mass"
    );
}

#[trace(
    "TC-3153",
    "FR-202-AC-5",
    "FR-202-AC-24",
    "FSpec-FR-411-AC-12",
    "FSpec-FR-413-AC-7",
    "FSpec-FR-413-AC-11"
)]
#[test]
fn undefined_replay_checks_first_read_location_control_and_package_ownership() {
    use fsl_replay::{ProbabilityWitnessError, ProbabilityWitnessReplay};
    let claims = "probabilistic Open using ev on M over (c: M::Coin) under Even on origin \
        { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }\n\
        probabilistic Decided using ev on M over (c: M::Coin) under Even on origin \
        { probability >= 0.5 [ always[0,3] holds(c.v = 1) ] }";
    let world = World::new(&prob_world::coin(claims));
    let subject = world.checker();
    let witness = undefined_evidence(&world, "Open");
    let limits = world.request("Open", ModelCheckLimits::default()).limits;
    let replay = |witness: &fsl_replay::ProbabilityUndefinedWitness| {
        subject.replay_undefined(&witness.path.item, witness, &limits, &Cancel::new())
    };
    assert!(matches!(
        replay(&witness),
        Ok(ProbabilityWitnessReplay::Reproduced(_))
    ));
    assert_eq!(witness.evaluation.site.position, 1);
    let mut forged = witness.clone();
    forged.evaluation.site.position = 0;
    assert!(matches!(
        replay(&forged),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let mut forged = witness.clone();
    forged.evaluation.cause =
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero);
    assert!(matches!(
        replay(&forged),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let mut forged = witness.clone();
    forged.product_state = forged.path.initial_key.clone();
    assert!(matches!(
        replay(&forged),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let mut forged = witness.clone();
    forged.evaluation.site.locus =
        fsl_replay::UndefinedLocus::ClaimPredicate(fsl_replay::ClaimPredicate::Target);
    assert!(matches!(
        replay(&forged),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    // Package ownership is the subject's own pairing (FR-1051): a subject
    // holds the one package its system was built from, so a foreign package
    // can no longer be paired with this system.
    let wrong_item = claim_identity(world.claim("Decided")).unwrap();
    assert!(matches!(
        subject.replay_undefined(&wrong_item, &witness, &limits, &Cancel::new()),
        Err(ProbabilityWitnessError::Refused)
    ));
}

/// FR-202-AC-47: a claim with no `on each` has no failing instance, so an
/// undefined witness that names one is refused.
#[trace("TC-637", "FR-202-AC-47")]
#[test]
fn undefined_replay_refuses_a_witness_that_names_an_instance() {
    use fsl_replay::{ProbabilityWitnessError, ProbabilityWitnessReplay};
    let claims = "probabilistic Open using ev on M over (c: M::Coin) under Even on origin \
        { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    let world = World::new(&prob_world::coin(claims));
    let subject = world.checker();
    let witness = undefined_evidence(&world, "Open");
    let limits = world.request("Open", ModelCheckLimits::default()).limits;
    let replay = |witness: &fsl_replay::ProbabilityUndefinedWitness| {
        subject.replay_undefined(&witness.path.item, witness, &limits, &Cancel::new())
    };
    assert!(matches!(
        replay(&witness),
        Ok(ProbabilityWitnessReplay::Reproduced(_))
    ));
    let mut named = witness.clone();
    named.path.instance = Some(named.path.binding.clone().expect("the claim binds `c`"));
    assert!(matches!(
        replay(&named),
        Err(ProbabilityWitnessError::Refused)
    ));
}

#[trace(
    "TC-3153",
    "FR-202-AC-25",
    "FR-202-AC-26",
    "FSpec-FR-411-AC-12",
    "FSpec-FR-413-AC-7"
)]
#[test]
fn undefined_replay_distinguishes_workload_repeated_keys_and_scheduler_choices() {
    use fsl_eval::simulation::model::TransitionId;
    use fsl_replay::{ProbabilityWitnessError, ProbabilityWitnessReplay};
    let claims = "probabilistic Work using inf on M over (c: M::Coin) under Even on origin \
        { probability >= 0.5 [ eventually holds(c.v = 1) ] }\n\
        probabilistic Every using inf on M over (c: M::Coin) under every scheduler on origin \
        { probability >= 0.5 [ eventually holds(c.v = 1) ] }\n\
        probabilistic Bounded using ev on M over (c: M::Coin) under every scheduler on origin \
        { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    let mut model = prob_world::coin(claims);
    model.operations.push(prob_world::Operation {
        name: "keep",
        parameters: vec![],
        modifies: vec![],
        deletes: false,
    });
    // Zero weight admits keep without changing the workload's drop probability.
    model.body = model.body.replace(
        "weight Coin::drop = 1;",
        "weight Coin::drop = 1; weight Coin::keep = 0;",
    );
    let world = World::new(&model);
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let subject = world.checker();
    let mut workload = undefined_evidence(&world, "Work");
    let every = undefined_evidence(&world, "Every");
    let bounded = undefined_evidence(&world, "Bounded");
    let pre_read: serde_json::Value =
        serde_json::from_slice(every.product_state.as_bytes()).unwrap();
    assert!(pre_read[5].is_null(), "unbounded monitor is null");
    assert!(pre_read[6].is_null(), "unbounded accumulator is null");
    let limits = world.request("Work", ModelCheckLimits::default()).limits;
    let initial = system
        .try_initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let workload_decl = system.input().probabilistic.workload("Even").unwrap();
    let returning = system.weighted_steps_with_cancel(&initial, workload_decl, &Cancel::new()).unwrap().unwrap().into_iter().find(|step| matches!(step.random.as_slice(), [filament_exact::Value::Integer(value)] if value == &Integer::from(1_i64))).unwrap();
    let TransitionId::Operation(transition) = returning.transition else {
        panic!("operation");
    };
    let action = returning.identity.unwrap();
    let first = fsl_replay::ProbabilityWitnessStep {
        choice: fsl_replay::ProductAction::Identity(
            fsl_replay::Schedule::of(&system, &action).unwrap(),
        ),
        action: Some(action),
        transition: Some(transition),
        draw: Some(returning.random),
        post: returning.post,
        post_key: workload.path.initial_key.clone(),
        resolved: None,
        elapsed: ratio(0, 1),
    };
    workload.path.paths[0].steps.insert(0, first);
    workload.evaluation.site.position = 2;
    let replay = |witness: &fsl_replay::ProbabilityUndefinedWitness| {
        subject.replay_undefined(&witness.path.item, witness, &limits, &Cancel::new())
    };
    let Ok(ProbabilityWitnessReplay::Reproduced(token)) = replay(&workload) else {
        panic!("workload permits the returning key");
    };
    assert_eq!(token.mass().expect("replayed path-set mass"), &ratio(1, 4));
    let mut repeated = workload;
    repeated.path.item = every.path.item.clone();
    repeated.path.scheduler = every.path.scheduler.clone();
    assert!(matches!(
        replay(&repeated),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let keep = system
        .actions_with_cancel(&initial, &Cancel::new())
        .unwrap()
        .unwrap()
        .into_iter()
        .find(|action| action.identity.operation.contains("keep"))
        .unwrap();
    for name in ["Every", "Bounded"] {
        let choice = fsl_replay::ProductAction::Identity(
            fsl_replay::Schedule::of(&system, &keep.identity).unwrap(),
        );
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
            RequestIndex::new(0),
            world.request(name, ModelCheckLimits::default()),
            move |path| {
                path.scheduler[0].1 =
                    fsl_replay::ProbabilisticSchedulerChoice::Deterministic(choice.clone());
            },
        );
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &Engines::fsl().unwrap(),
                vec![item],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        assert!(matches!(record.terminal().unwrap().value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(code))
                if *code == fsl_foundation::diagnostic::Code::InvalidRuntimeInput));
        assert!(record.probabilistic_counterexample.is_none());
    }
    for mut wrong in [every.clone(), bounded] {
        wrong.path.scheduler[0].1 = fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
            fsl_replay::ProductAction::Identity(
                fsl_replay::Schedule::of(&system, &keep.identity).unwrap(),
            ),
        );
        assert!(matches!(
            replay(&wrong),
            Err(ProbabilityWitnessError::Refused)
        ));
    }
    let own_item = claim_identity(world.claim("Work")).unwrap();
    assert!(TerminalRecord::refuted_by_probability_witness(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-5"),
        &own_item,
        &token
    )
    .is_some());
    let other_item = claim_identity(world.claim("Every")).unwrap();
    assert!(TerminalRecord::refuted_by_probability_witness(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-5"),
        &other_item,
        &token
    )
    .is_none());
}

#[trace("TC-3153", "FR-202-AC-26", "FSpec-FR-411-AC-12", "FSpec-FR-413-AC-7")]
#[test]
fn undefined_replay_preserves_limits_and_cancellation_at_the_final_poll() {
    use fsl_replay::{ProbabilityWitnessError, ProbabilityWitnessReplay};
    let claim = "probabilistic Dropped using ev on M over (c: M::Coin) under Even on origin \
        { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    let world = World::new(&prob_world::coin(claim));
    let subject = world.checker();
    let witness = undefined_evidence(&world, "Dropped");
    let limits = world.request("Dropped", ModelCheckLimits::default()).limits;
    let mut key_meter = filament_exact::Meter::new(filament_exact::ScalarLimits {
        work_units: 0,
        ..prob_world::UNLIMITED
    });
    let exhausted = key_meter
        .charge(filament_exact::Charge::new(
            filament_exact::ChargePoint::CollectionMemberTest,
        ))
        .unwrap_err();
    assert!(matches!(
        ProbabilityWitnessError::from(fsl_replay::ProbabilityDocumentError::Accounting(Box::new(
            exhausted
        ))),
        ProbabilityWitnessError::Limit {
            limit: ModelCheckLimit::EvaluationMeter { .. },
            value: 0
        }
    ));
    for budget in ["work", "expansion", "storage", "paths"] {
        let mut request = world.request("Dropped", ModelCheckLimits::default());
        match budget {
            "work" => request.subject.simulation.limits.meter.work_units = 0,
            "expansion" => request.subject.simulation.limits.expansion.max_candidates = 0,
            "storage" => request.limits.document.storage_bytes = 0,
            "paths" => request.limits.max_witness_paths = 0,
            _ => unreachable!(),
        }
        let record = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &Engines::fsl().unwrap(),
                vec![exact_probabilistic_item(RequestIndex::new(0), request)],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        assert!(
            matches!(
                record.terminal().expect("stopped terminal").value(),
                TerminalValue::Incomplete(IncompleteCause::LimitReached { .. })
            ),
            "{budget}: {record:?}"
        );
        assert!(record.probabilistic_counterexample.is_none(), "{budget}");
        assert!(record.exact_probabilistic.is_none(), "{budget}");
    }
    for budget in ["work", "expansion"] {
        let mut input = world.subject_input();
        match budget {
            "work" => input.limits.meter.work_units = 0,
            "expansion" => input.limits.expansion.max_candidates = 0,
            _ => unreachable!(),
        }
        let meter = input.limits.meter;
        let expansion = input.limits.expansion;
        let replay_subject = fsl_replay::ProbabilityCheckSubject::from_checked(
            &world.package,
            input,
            &Cancel::new(),
        )
        .expect("limited replay subject admits without rebuilding evidence");
        let error = replay_subject
            .replay_undefined(&witness.path.item, &witness, &limits, &Cancel::new())
            .expect_err("native replay must exhaust its own budget");
        let ProbabilityWitnessError::Build(issue) = error else {
            panic!("expected typed replay exhaustion, got {error:?}");
        };
        let settled = fsl_replay::settle_exact_prob_build_issue(
            *issue,
            fsl_replay::statistical::SubjectLimits {
                expansion,
                meter: &meter,
            },
        )
        .expect("the fixture native construction succeeds");
        assert!(
            matches!(
                (budget, settled.value()),
                (
                    "work",
                    TerminalValue::Incomplete(IncompleteCause::LimitReached {
                        limit: ModelCheckLimit::EvaluationMeter { .. },
                        value: 0,
                        required: None,
                    })
                ) | (
                    "expansion",
                    TerminalValue::Incomplete(IncompleteCause::LimitReached {
                        limit: ModelCheckLimit::MaxCandidates,
                        value: 0,
                        required: None,
                    })
                )
            ),
            "{budget}: {settled:?}"
        );
    }
    let run = |limits: &fsl_analyze::exact_probabilistic::ExactProbLimits, cancel: &Cancel| {
        subject.replay_undefined(&witness.path.item, &witness, limits, cancel)
    };
    let mut stopped = limits;
    stopped.model.limits.max_states = 0;
    assert!(matches!(
        run(&stopped, &Cancel::new()),
        Err(ProbabilityWitnessError::Graph(
            ExactProbabilityGraphError::LimitReached
        ))
    ));
    let mut stopped = limits;
    stopped.model.limits.max_transitions = 0;
    assert!(matches!(
        run(&stopped, &Cancel::new()),
        Err(ProbabilityWitnessError::Graph(
            ExactProbabilityGraphError::EdgeLimitReached
        ))
    ));
    let mut stopped = limits;
    stopped.document.storage_bytes = 0;
    assert!(matches!(
        run(&stopped, &Cancel::new()),
        Err(ProbabilityWitnessError::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: 0
        })
    ));
    let polls = Arc::new(AtomicU32::new(0));
    let count = Arc::clone(&polls);
    let counting = Cancel::observing(move || {
        count.fetch_add(1, Ordering::Relaxed);
    });
    assert!(matches!(
        run(&limits, &counting),
        Ok(ProbabilityWitnessReplay::Reproduced(_))
    ));
    let final_poll = polls.load(Ordering::Relaxed);
    assert!(final_poll > 0);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancelled = Cancel::new();
        cancelled.cancel(cause);
        assert!(
            matches!(run(&limits, &cancelled), Err(ProbabilityWitnessError::Graph(ExactProbabilityGraphError::Cancelled(found))) if found == cause)
        );
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let seen = Arc::new(AtomicU32::new(0));
        let count = Arc::clone(&seen);
        let cancel = Cancel::observing(move || {
            if count.fetch_add(1, Ordering::Relaxed) + 1 == final_poll {
                weak.upgrade().unwrap().get().unwrap().cancel(cause);
            }
        });
        slot.set(cancel.clone()).unwrap();
        assert!(
            matches!(run(&limits, &cancel), Err(ProbabilityWitnessError::Graph(ExactProbabilityGraphError::Cancelled(found))) if found == cause)
        );
    }
}

/// Rebuild every offered key under the actual checked claim, deliberately
/// continuing even after its monitor decides to forge an adversarial path.
fn rekey_undefined(
    world: &World,
    name: &str,
    witness: &mut fsl_replay::ProbabilityUndefinedWitness,
) {
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    use fsl_eval::automaton::QualifiedBoundedMonitor;
    use fsl_eval::simulation::model::PredicateReading;
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let claim = world.claim(name);
    witness.path.item = claim_identity(claim).unwrap();
    let binding = claim_binding(&system, claim).unwrap();
    let reference = binding.as_ref().map(|b| &b.reference);
    let context = monitor_context(claim, reference).unwrap();
    let ProbForm::Probability {
        event: Event::Formula { formula, .. },
        ..
    } = &claim.form()
    else {
        panic!("bounded formula");
    };
    let mut monitor =
        QualifiedBoundedMonitor::for_observations(formula.formula(), &context, 100).unwrap();
    let predicate = formula.condition(monitor.atom().index()).unwrap();
    witness.evaluation.site.locus = fsl_replay::UndefinedLocus::Atom(
        filament_checked::model::temporal::FormulaNodeId::from_arena_index(monitor.atom().index()),
    );
    let mut control = None;
    for position in 0..=witness.path.paths[0].steps.len() {
        let state = if position == 0 {
            &witness.path.initial
        } else {
            &witness.path.paths[0].steps[position - 1].post
        };
        let readings = system
            .state_predicates_with_cancel(state, &[(predicate, reference)], &Cancel::new())
            .unwrap();
        match readings.as_slice() {
            [PredicateReading::True] | [PredicateReading::False] => {
                let truth = matches!(readings[0], PredicateReading::True);
                control = Some(
                    match control {
                        None => monitor.start(truth),
                        Some(before) => monitor.step(before, truth),
                    }
                    .unwrap(),
                );
            }
            [PredicateReading::Undefined { cause, .. }] => {
                witness.evaluation.cause = cause.clone();
            }
            other => panic!("unexpected letter: {other:?}"),
        }
        let monitor_key = match control {
            Some(control) => monitor.key(control),
            None => monitor.unread_key(),
        }
        .unwrap();
        let raw = system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .unwrap()
            .0;
        let key = fsl_replay::model_product_key(
            reference,
            &raw,
            Some(&monitor_key),
            fsl_replay::ProbabilityDocumentIoLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        if position == 0 {
            witness.path.initial_key = key.clone();
        } else {
            witness.path.paths[0].steps[position - 1].post_key = key.clone();
        }
        witness.product_state = key;
    }
}

#[trace("TC-3153", "FR-202-AC-24")]
#[test]
fn undefined_replay_stops_at_decisions_with_matching_claim_keys() {
    use fsl_replay::ProbabilityWitnessReplay;
    let claims = "probabilistic Open using ev on M over (c: M::Coin) under Even on origin { probability >= 0.5 [ always[0,3] holds(c.armed or not c.armed) ] }\n\
        probabilistic Initial using ev on M over (c: M::Coin) under Even on origin { probability >= 0.5 [ always[0,3] holds(c.armed) ] }\n\
        probabilistic Later using ev on M over (c: M::Coin) under Even on origin { probability >= 0.5 [ always[0,3] holds(not c.armed) ] }";
    let world = World::new(&prob_world::armed_coin(claims));
    let witness = undefined_evidence(&world, "Open");
    assert_eq!(witness.evaluation.site.position, 2);
    let subject = world.checker();
    let mut decisions = Vec::new();
    for name in ["Initial", "Later"] {
        let mut forged = witness.clone();
        rekey_undefined(&world, name, &mut forged);
        let limits = world.request(name, ModelCheckLimits::default()).limits;
        decisions.push((
            name,
            matches!(
                subject.replay_undefined(&forged.path.item, &forged, &limits, &Cancel::new()),
                Ok(ProbabilityWitnessReplay::Parity)
            ),
        ));
    }
    assert!(
        decisions.iter().all(|(_, parity)| *parity),
        "decided controls must reject matching-key continuations: {decisions:?}"
    );
}

#[test]
fn defined_horizon_zero_always_items_settle_with_checked_exact_evidence() {
    let claims = "probabilistic True using ev on M over (c: M::Coin) under Even on origin { probability >= 0.5 [ always[0,0] holds(c.v = 0) ] }\n\
        probabilistic False using ev on M over (c: M::Coin) under Even on origin { probability >= 0.5 [ always[0,0] holds(c.v = 1) ] }";
    let mut model = prob_world::coin(claims);
    model
        .body
        .push_str("\npre Never using v on M::Coin::drop { false }\n");
    let world = World::new(&model);
    let proved = settle(&world, "True", ModelCheckLimits::default());
    let terminal = proved.terminal().expect("the bounded always claim settles");
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        certification: Certification::Certified,
    } = terminal.value()
    else {
        panic!("the initially true horizon-zero claim proves: {proved:?}");
    };
    assert_eq!(value.value(), &ratio(1, 1));
    let certificate = proved
        .exact_probabilistic
        .as_ref()
        .expect("accepted evidence");
    assert_eq!(certificate.value, ratio(1, 1));
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let subject = world.checker();
    let identity = claim_identity(world.claim("True")).unwrap();
    let checked = subject
        .check_document(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            terminal
                .exact_certificate_document()
                .expect("the exact document"),
            fsl_replay::ProbabilityDocumentLimits::for_exact(
                &world.request("True", ModelCheckLimits::default()).limits,
                prob_world::UNLIMITED,
            ),
            &Cancel::new(),
        )
        .expect("the independent checker reads bounded always evidence");
    let ExactProbabilityCertificateCheck::Accepted(accepted) = checked else {
        panic!("the genuine exact certificate accepts: {checked:?}");
    };
    assert_eq!(accepted.value(), &ratio(1, 1));
    assert_eq!(accepted.certificate(), &certificate.certificate);
    assert!(proved.probabilistic_counterexample.is_none());

    let refuted = settle(&world, "False", ModelCheckLimits::default());
    assert!(matches!(
        refuted.terminal().expect("the false claim settles").value(),
        TerminalValue::Refuted
    ));
    assert!(refuted.exact_probabilistic.is_none());
    let witness = refuted
        .probabilistic_counterexample
        .as_ref()
        .expect("reproduced evidence")
        .evidence();
    let replayed = subject
        .replay_witness(
            &witness.item,
            witness,
            &world.request("False", ModelCheckLimits::default()).limits,
            &Cancel::new(),
        )
        .expect("the false horizon-zero claim replays");
    let fsl_replay::ProbabilityWitnessReplay::Reproduced(token) = replayed else {
        panic!("the counterexample reproduces the refutation");
    };
    assert_eq!(token.mass().expect("replayed path-set mass"), &ratio(1, 1));
    assert_same_horizon_zero_witness(&system, token.evidence(), witness);
}

/// Horizon zero's cylinder has no steps or subsystem. Compare every witness
/// member, using the model's canonical state key for its semantic initial state.
fn assert_same_horizon_zero_witness(
    system: &ModelSystem<'_>,
    reproduced: &fsl_replay::ProbabilisticCounterexample,
    expected: &fsl_replay::ProbabilisticCounterexample,
) {
    assert_eq!(reproduced.item, expected.item);
    assert_eq!(reproduced.binding, expected.binding);
    assert_eq!(
        system
            .state_key(
                &reproduced.initial,
                filament_semantic_value::identity_limits::IdentityLimits::default()
            )
            .unwrap(),
        system
            .state_key(
                &expected.initial,
                filament_semantic_value::identity_limits::IdentityLimits::default()
            )
            .unwrap()
    );
    assert_eq!(reproduced.initial_key, expected.initial_key);
    assert_eq!(reproduced.scheduler, expected.scheduler);
    for witness in [reproduced, expected] {
        assert_eq!(witness.paths.len(), 1, "one initial-state cylinder");
        assert!(witness.paths[0].steps.is_empty(), "no horizon-zero step");
        assert!(witness.subsystem.is_none(), "path-set evidence only");
    }
}

fn external_always_world(bound: &str) -> World {
    let claim = format!("probabilistic External using ev on M over (c: M::Coin) under Even on origin {{ probability {bound} [ always[0,0] holds(c.v = 0) ] }}");
    let mut model = prob_world::coin(&claim);
    model
        .body
        .push_str("\npre Never using v on M::Coin::drop { false }\n");
    World::new(&model)
}

fn external_always_initial_key(world: &World, system: &ModelSystem<'_>) -> ProbabilityProductKey {
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    use fsl_eval::automaton::QualifiedBoundedMonitor;
    let claim = world.claim("External");
    let binding = claim_binding(system, claim).unwrap();
    let reference = binding.as_ref().map(|binding| &binding.reference);
    let context = monitor_context(claim, reference).unwrap();
    let ProbForm::Probability {
        event: Event::Formula { formula, .. },
        ..
    } = &claim.form()
    else {
        panic!("bounded formula");
    };
    let mut monitor =
        QualifiedBoundedMonitor::for_observations(formula.formula(), &context, 100).unwrap();
    let control = monitor.start(true).unwrap();
    let monitor_key = monitor.key(control).unwrap();
    let raw = system
        .state_key(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .unwrap()
        .0;
    fsl_replay::model_product_key(
        reference,
        &raw,
        Some(&monitor_key),
        fsl_replay::ProbabilityDocumentIoLimits::default(),
        &Cancel::new(),
    )
    .unwrap()
}

#[test]
fn external_always_probability_certificate_is_accepted_and_a_tampered_one_rejected() {
    let world = external_always_world(">= 0.5");
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let subject = world.checker();
    let key = external_always_initial_key(&world, &system);
    let identity = claim_identity(world.claim("External")).unwrap();
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: identity.clone(),
        targets: vec![key.clone()],
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: fsl_replay::ProbabilityObjective::Workload,
        timed: None,
        values: vec![fsl_replay::ExactProbabilityValue {
            state: key.clone(),
            value: ratio(1, 1),
        }],
        ranking: vec![(key, 0)],
        policy: None,
    };
    let limits = fsl_replay::ProbabilityDocumentLimits {
        bytes: 1 << 20,
        storage_bytes: 1 << 24,
        states: 100,
        edges: 100,
        scalar_bits: 256,
        accounting: prob_world::UNLIMITED,
    };
    let bytes = fsl_replay::write_probability_certificate(&document, limits, &Cancel::new())
        .expect("well-formed externally offered certificate");
    let checked = subject.check_document(
        world.package.checked().probabilistic_model().claims(),
        &identity,
        &bytes,
        limits,
        &Cancel::new(),
    );
    let ExactProbabilityCertificateCheck::Accepted(accepted) =
        checked.expect("the bounded always document is admitted")
    else {
        panic!("the genuine horizon-zero certificate accepts");
    };
    assert_eq!(accepted.value(), &ratio(1, 1));
    assert_eq!(accepted.certificate().values, document.values);
    assert_eq!(accepted.document(), Some(bytes.as_slice()));
    let mut tampered = document;
    tampered.values[0].value = ratio(0, 1);
    let tampered =
        fsl_replay::write_probability_certificate(&tampered, limits, &Cancel::new()).unwrap();
    assert!(matches!(
        subject.check_document(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            &tampered,
            limits,
            &Cancel::new(),
        ),
        Ok(ExactProbabilityCertificateCheck::Rejected(_))
    ));
}

#[test]
fn external_always_path_set_replays_and_refutes_the_upper_bound() {
    let world = external_always_world("<= 0.5");
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let subject = world.checker();
    let key = external_always_initial_key(&world, &system);
    let identity = claim_identity(world.claim("External")).unwrap();
    let binding = claim_binding(&system, world.claim("External")).unwrap();
    let witness = fsl_replay::ProbabilisticCounterexample {
        item: identity.clone(),
        binding: binding.map(|binding| binding.reference),
        instance: None,
        initial: system
            .try_initial()
            .expect("the fixture native initial domain constructs")
            .remove(0),
        initial_key: key,
        scheduler: Vec::new(),
        paths: vec![fsl_replay::ProbabilityWitnessPath { steps: Vec::new() }],
        subsystem: None,
    };
    let limits = world
        .request("External", ModelCheckLimits::default())
        .limits;
    let replay = subject
        .replay_witness(&identity, &witness, &limits, &Cancel::new())
        .expect("the bounded always path set replays");
    let fsl_replay::ProbabilityWitnessReplay::Reproduced(token) = replay else {
        panic!("the initial accepting cylinder refutes the upper bound");
    };
    assert_eq!(token.mass().expect("replayed path-set mass"), &ratio(1, 1));
    assert_same_horizon_zero_witness(&system, token.evidence(), &witness);
}

/// FR-203-AC-1 and FR-1042-AC-6: a bounded claim whose exact value outgrows
/// `max_rational_bits` settles `proved` with `ValueBounds` and
/// `BackwardInduction{64}` when the interval clears the threshold. The
/// claim-side `lower` document and its `upper` counterpart are both accepted.
#[trace("TC-638", "FR-203-AC-1")]
#[trace("TC-2066", "FR-1042-AC-6")]
#[test]
fn a_bounded_claim_past_the_rational_budget_proves_with_value_bounds() {
    let claim = "probabilistic NoFault using ev on M over (n: M::Node) under Steady \
         on origin { probability >= 0.999 [ always[0,1000] holds(n.healthy) ] }";
    let world = World::new(&prob_world::no_fault(claim));
    let mut request = world.request("NoFault", ModelCheckLimits::default());
    request.limits.max_rational_bits = 1024;
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(RequestIndex::new(0), request);
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let terminal = record.terminal().expect("a terminal record");
    let TerminalValue::Proved {
        basis:
            ProofBasis::ValueBounds {
                lower,
                upper,
                method,
                entries,
                ..
            },
        certification: Certification::Certified,
    } = terminal.value()
    else {
        panic!("a decided interval proves: {record:#?}");
    };
    assert_eq!(
        method,
        &fsl_replay::BoundsMethod::BackwardInduction { precision_bits: 64 }
    );
    let fsl_replay::ExactBound::Finite(upper) = upper else {
        panic!("complete product interval has a finite upper endpoint");
    };
    let exact = ratio(9_999_999, 10_000_000)
        .pow(&Integer::from(1000_i64))
        .expect("positive integer exponent");
    assert!(lower.value() <= &exact && &exact <= upper.value());
    assert!(lower.value() > &ratio(999, 1000));
    assert!(
        upper.value().sub(lower.value()) <= ratio(2 * 1001, 1).divided_by_power_of_two(64),
        "the interval is no wider than FR-197-AC-3's"
    );
    assert_eq!(entries.len(), 1);
    assert!(matches!(
        &entries[0].value,
        ExactOrBounds::Bounds { lower: l, upper: u }
            if l == lower && u == &fsl_replay::ExactBound::Finite(upper.clone())
    ));
    let kind = |bytes: Option<&[u8]>| {
        let document: serde_json::Value =
            serde_json::from_slice(bytes.expect("the record carries the document"))
                .expect("a JSON document");
        assert_eq!(
            document["objective"]["profile"],
            "filament.probability-objective/value-bounds/v1"
        );
        assert_eq!(
            document["objective"]["base"]["profile"],
            "filament.probability-objective/reachability/v1"
        );
        document["kind"].as_str().expect("a kind").to_owned()
    };
    assert_eq!(kind(terminal.exact_certificate_document()), "lower");
    assert_eq!(kind(terminal.exact_counterpart_document()), "upper");
}

/// FR-1042-AC-6: the checker accepts the claim-side `lower` document and the
/// `upper` counterpart, and refuses either one relabelled as the other side,
/// since the `lower` document's ranking and the `upper` document's absence of
/// one are what each side's inequality rests on.
#[trace("TC-2066", "FR-1042-AC-6")]
#[test]
fn a_value_bounds_document_is_accepted_only_for_the_side_it_certifies() {
    let claim = "probabilistic NoFault using ev on M over (n: M::Node) under Steady \
         on origin { probability >= 0.999 [ always[0,1000] holds(n.healthy) ] }";
    let world = World::new(&prob_world::no_fault(claim));
    let mut request = world.request("NoFault", ModelCheckLimits::default());
    request.limits.max_rational_bits = 1024;
    let request_limits = request.limits;
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(RequestIndex::new(0), request);
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let terminal = record.terminal().expect("a terminal record");
    let lower = terminal
        .exact_certificate_document()
        .expect("lower")
        .to_vec();
    let upper = terminal
        .exact_counterpart_document()
        .expect("upper")
        .to_vec();
    let subject = world.checker();
    let identity = claim_identity(world.claim("NoFault")).unwrap();
    // Replay under the request's own limits, with no scalar bound widened by hand.
    let limits =
        fsl_replay::ProbabilityDocumentLimits::for_interval(&request_limits, prob_world::UNLIMITED);
    let check = |bytes: &[u8], role| {
        subject.check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            bytes,
            role,
            limits,
            &Cancel::new(),
        )
    };
    let (claim, counterpart) = (
        fsl_replay::CertificateRole::Claim,
        fsl_replay::CertificateRole::Counterpart,
    );
    for (bytes, bound, role) in [
        (&lower, fsl_replay::SubsystemBoundKind::Lower, claim),
        (&upper, fsl_replay::SubsystemBoundKind::Upper, counterpart),
    ] {
        let Ok(ExactProbabilityCertificateCheck::Accepted(accepted)) = check(bytes, role) else {
            panic!("the {bound:?} document is accepted");
        };
        assert_eq!(accepted.bound(), Some(bound));
    }
    let text = |bytes: &[u8]| String::from_utf8(bytes.to_vec()).unwrap();
    let relabelled_lower = text(&lower).replace("\"kind\":\"lower\"", "\"kind\":\"upper\"");
    let relabelled_upper = text(&upper).replace("\"kind\":\"upper\"", "\"kind\":\"lower\"");
    for (bytes, role) in [(relabelled_lower, counterpart), (relabelled_upper, claim)] {
        assert!(
            !matches!(
                check(bytes.as_bytes(), role),
                Ok(ExactProbabilityCertificateCheck::Accepted(_))
            ),
            "a side's document does not certify the other side"
        );
    }
}

const INTERVAL_CLAIM: &str = "probabilistic NoFault using ev on M over (n: M::Node) under Steady \
     on origin { probability >= 0.999 [ always[0,1000] holds(n.healthy) ] }";

/// Settle `INTERVAL_CLAIM` past a 1,024-bit exact budget, with `tamper` applied
/// to each self-checked interval document in the order `lower`, `upper`, then
/// the same pair again for each precision raise.
fn settle_interval_claim<'a>(
    tamper: impl Fn(&mut fsl_replay::ExactProbabilityCertificate) + 'a,
) -> fsl_analyze::analyze::AnalyzeRecord {
    let world = World::new(&prob_world::no_fault(INTERVAL_CLAIM));
    let mut request = world.request("NoFault", ModelCheckLimits::default());
    request.limits.max_rational_bits = 1024;
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item_tampered(RequestIndex::new(0), request, tamper);
    {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0)
}

/// The first value strictly between the terminals, which no equation pins to
/// 0 or 1.
fn interior_value(
    certificate: &mut fsl_replay::ExactProbabilityCertificate,
) -> &mut fsl_replay::ExactProbabilityValue {
    certificate
        .values
        .iter_mut()
        .find(|entry| ratio(0, 1) < entry.value && entry.value < ratio(1, 1))
        .expect("an undecided state")
}

/// FR-1042-AC-5 and FR-203-AC-9: a `lower` end raised above what its one-step
/// equation allows is rejected `InequalityFails` at that state, and an `upper`
/// end lowered below it is the counterpart's rejection, settling `inconclusive`
/// with the counterpart's rule and locus although the claim side is accepted.
/// The corruption repeats at every precision, so the rejection is final.
#[trace("TC-3151", "FR-1042-AC-5")]
#[trace("TC-3151", "FR-203-AC-9")]
#[test]
fn a_raised_lower_end_or_a_lowered_upper_end_is_rejected_by_its_inequality() {
    for corrupted_side in [0_usize, 1] {
        let calls = std::cell::Cell::new(0_usize);
        let touched = std::cell::RefCell::new(None);
        let record = settle_interval_claim(|certificate| {
            let call = calls.get();
            calls.set(call + 1);
            if call % 2 != corrupted_side {
                return;
            }
            let entry = interior_value(certificate);
            entry.value = if corrupted_side == 0 {
                entry.value.add(&ratio(1, 1)).divided_by_power_of_two(1)
            } else {
                entry.value.divided_by_power_of_two(1)
            };
            *touched.borrow_mut() = Some(entry.state.clone());
        });
        let key = touched.borrow().clone().expect("a tampered state");
        assert!(
            matches!(
                record.terminal().expect("a terminal record").value(),
                TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at })
                    if *rule == CertificateRule::InequalityFails
                        && matches!(at.as_locus(), CertificateLocus::ProbabilityProductState(actual) if actual == &key)
            ),
            "side {corrupted_side}: {record:#?}"
        );
        assert!(calls.get() > 2, "the precision was raised before settling");
    }
}

/// FR-1042's Conditions: a rejected self-checked document raises the precision
/// (doubling, up to `max_precision_bits`) before it settles. The first pair of
/// documents here is corrupted and the second, at 128 bits, proves.
#[trace("TC-3151", "FR-1042-AC-6")]
#[test]
fn a_rejected_interval_document_raises_the_precision_and_then_proves() {
    let calls = std::cell::Cell::new(0_usize);
    let record = settle_interval_claim(|certificate| {
        let call = calls.get();
        calls.set(call + 1);
        if call == 0 {
            let entry = interior_value(certificate);
            entry.value = entry.value.add(&ratio(1, 1)).divided_by_power_of_two(1);
        }
    });
    let TerminalValue::Proved {
        basis: ProofBasis::ValueBounds { method, .. },
        certification: Certification::Certified,
    } = record.terminal().expect("a terminal record").value()
    else {
        panic!("the raised precision proves: {record:#?}");
    };
    assert_eq!(
        method,
        &fsl_replay::BoundsMethod::BackwardInduction {
            precision_bits: 128
        }
    );
    assert_eq!(calls.get(), 4, "one corrupted pair, one accepted pair");
}

/// FR-1042-AC-6: the `lower` document ranks every undecided key by its remaining
/// horizon (1 through 1,000 here), and its `upper` counterpart carries no
/// ranking; a rank changed by one is rejected `RankBroken` at that key.
#[trace("TC-3151", "FR-1042-AC-6")]
#[test]
fn the_lower_document_ranks_by_remaining_horizon_and_a_changed_rank_is_broken() {
    let world = World::new(&prob_world::no_fault(INTERVAL_CLAIM));
    let mut request = world.request("NoFault", ModelCheckLimits::default());
    request.limits.max_rational_bits = 1024;
    let request_limits = request.limits;
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(RequestIndex::new(0), request);
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let terminal = record.terminal().expect("a terminal record");
    let mut lower: serde_json::Value =
        serde_json::from_slice(terminal.exact_certificate_document().expect("lower")).unwrap();
    let upper: serde_json::Value =
        serde_json::from_slice(terminal.exact_counterpart_document().expect("upper")).unwrap();
    assert!(upper.get("ranking").is_none(), "{upper}");
    let mut ranks: Vec<u64> = lower["ranking"]
        .as_array()
        .expect("the lower document's ranking")
        .iter()
        .map(|row| row["rank"].as_u64().expect("a rank"))
        .collect();
    ranks.sort_unstable();
    // The two decided keys rank 0; every undecided key ranks its remaining horizon.
    assert_eq!(ranks[..2], [0, 0]);
    assert_eq!(ranks[2..], (1..=1000).collect::<Vec<u64>>());
    let subject = world.checker();
    let identity = claim_identity(world.claim("NoFault")).unwrap();
    let limits =
        fsl_replay::ProbabilityDocumentLimits::for_interval(&request_limits, prob_world::UNLIMITED);
    let first = lower["ranking"]
        .as_array_mut()
        .and_then(|rows| rows.iter_mut().find(|row| row["rank"].as_u64() > Some(0)))
        .expect("an undecided key");
    first["rank"] = serde_json::json!(first["rank"].as_u64().unwrap() + 1);
    let checked = subject
        .check_document(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            &serde_json::to_vec(&lower).unwrap(),
            limits,
            &Cancel::new(),
        )
        .expect("a well-formed document");
    let ExactProbabilityCertificateCheck::Rejected(rejection) = checked else {
        panic!("a changed rank is rejected");
    };
    assert_eq!(rejection.rule, ProbabilityCertificateRule::RankBroken);
    assert!(
        matches!(rejection.at, ProbabilityCertificateLocus::ProductState(_)),
        "{:?}",
        rejection.at
    );
}

/// FR-255 and FR-1042: an exact document's scalar bound is exactly
/// `max_rational_bits`, whatever `max_precision_bits` is; only a dyadic
/// interval document's bound widens to sixteen bits per bit of
/// `max_precision_bits`, and a stop names the setting that raises the bound
/// that stopped it, with that setting's own value.
#[trace("TC-2066", "FR-1042-AC-6")]
#[test]
fn only_an_interval_documents_scalar_bound_widens_and_names_its_own_setting() {
    use fsl_replay::{ModelCheckLimit, ProbabilityDocumentLimits};
    let limits = |rational: u64, precision: u32| fsl_replay::ExactProbLimits {
        max_rational_bits: rational,
        max_precision_bits: precision,
        ..Default::default()
    };
    for (rational, precision, widened, setting) in [
        (
            4,
            4096,
            65_536,
            (ModelCheckLimit::ExactProbMaxPrecisionBits, 4096),
        ),
        (
            1024,
            64,
            1024,
            (ModelCheckLimit::ExactProbMaxRationalBits, 1024),
        ),
        (
            1024,
            128,
            2048,
            (ModelCheckLimit::ExactProbMaxPrecisionBits, 128),
        ),
        (
            65_536,
            4096,
            65_536,
            (ModelCheckLimit::ExactProbMaxRationalBits, 65_536),
        ),
    ] {
        let request = limits(rational, precision);
        assert_eq!(
            ProbabilityDocumentLimits::for_exact(&request, prob_world::UNLIMITED).scalar_bits,
            rational,
            "an exact document keeps max_rational_bits"
        );
        assert_eq!(
            ProbabilityDocumentLimits::for_interval(&request, prob_world::UNLIMITED).scalar_bits,
            widened
        );
        assert_eq!(
            ProbabilityDocumentLimits::interval_scalar_setting(&request),
            setting
        );
    }
}

/// FR-281 "Engine refusals": a document-storage budget or a cancel that stops a
/// refutation is `incomplete`, at every size and every poll, never
/// `unsupported`/`not-yet-implemented` and never a fault. This guard also passes
/// before the QSL-2850 change: its fault exits need fault injection.
#[trace("TC-763", "FR-281-AC-6")]
#[test]
fn a_refutation_settles_refuted_or_incomplete_at_every_storage_budget_and_cancel_poll() {
    let world = World::new(&prob_world::link(CLAIMS));
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let run = |storage: Option<u64>, cancel: &Cancel| {
        let mut request = world.request("Unlikely", ModelCheckLimits::default());
        if let Some(bytes) = storage {
            request.limits.document.storage_bytes = bytes;
        }
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(RequestIndex::new(0), request);
        {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![item],
                cancel,
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0)
    };
    let settled_or_stopped = |record: &fsl_analyze::analyze::AnalyzeRecord, what: &str| {
        assert!(
            matches!(
                record.terminal().expect("a terminal record").value(),
                TerminalValue::Refuted | TerminalValue::Incomplete(_)
            ),
            "{what}: {record:#?}"
        );
    };
    let live = Cancel::new();
    let _counting = live.count_charges();
    let control = run(None, &live);
    assert!(
        matches!(
            control.terminal().expect("a terminal record").value(),
            TerminalValue::Refuted
        ),
        "the positive control refutes"
    );
    let total = live.charges();
    let mut stopped = 0_u32;
    for bytes in [0_u64, 1, 16, 64, 256, 1024, 4096, 16_384, 65_536] {
        let record = run(Some(bytes), &Cancel::new());
        settled_or_stopped(&record, &format!("storage {bytes}"));
        stopped += u32::from(matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(_))
        ));
    }
    assert!(stopped > 0, "some storage budget must stop the replay");
    let stride = (total / 6).max(1);
    for at in (1..=total).step_by(stride as usize) {
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let polls = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if seen.fetch_add(1, Ordering::Relaxed) + 1 == at {
                weak.upgrade()
                    .expect("the run owns the slot")
                    .get()
                    .expect("the slot is initialized")
                    .cancel(CancelCause::Requested);
            }
        });
        slot.set(cancel.clone()).expect("initialized once");
        settled_or_stopped(
            &run(None, &cancel),
            &format!("cancel at poll {at} of {total}"),
        );
    }
}
