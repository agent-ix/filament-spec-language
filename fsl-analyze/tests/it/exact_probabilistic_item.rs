// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-281-AC-1 and AC-6 (TC-762, TC-763) for EN-5: an unbounded reachability
//! claim compiled from source runs through `analyze_items` on the EN-5
//! adapter, which builds the product, solves it exactly, has the core's
//! checker accept the certificate and only then settles `proved`.
//!
use filament_exact::{Cancel, CancelCause, Rational};
use fsl_analyze::analyze::{
    analyze_items, exact_probabilistic_item, exact_probabilistic_item_tampered, Engines,
};
use fsl_analyze::analyze::{claim_identity, monitor_context};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{ExplorationLimits, TransitionSystem};
use fsl_foundation::evidence::EvidenceMode;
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
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;
use std::sync::{atomic::Ordering, Arc};

fn bounded_object_reference(
    reference: &filament_exact::ObjectReference,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> filament_exact::ObjectReference {
    let universe = filament_exact::UniverseId::construct(
        reference.universe().root_type().clone(),
        bounds,
        storage,
    )
    .expect("the fixture universe fits route bounds");
    let object_type = reference
        .object_type()
        .checked_copy(bounds, storage)
        .expect("the fixture object type fits route bounds");
    let object = filament_exact::ObjectId::construct(
        reference.object().as_str().to_owned(),
        bounds,
        storage,
    )
    .expect("the fixture object identity fits route bounds");
    filament_exact::ObjectReference::construct(universe, object_type, object)
}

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
    fixture_rational(numerator, denominator)
}

fn settle(
    world: &World,
    claim: &str,
    limits: ModelCheckLimits,
) -> fsl_analyze::analyze::AnalyzeRecord {
    settle_with_evidence(world, claim, limits, EvidenceMode::Checked)
}

fn settle_with_evidence(
    world: &World,
    claim: &str,
    limits: ModelCheckLimits,
    mode: EvidenceMode,
) -> fsl_analyze::analyze::AnalyzeRecord {
    settle_request_with_evidence(world.request(claim, limits), mode)
}

fn settle_request_with_evidence(
    request: fsl_analyze::exact_probabilistic::ProductRequest<'_>,
    mode: EvidenceMode,
) -> fsl_analyze::analyze::AnalyzeRecord {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = fsl_analyze::analyze::exact_probabilistic_item_with_evidence(
        RequestIndex::new(0),
        request,
        crate::route::value_limits(),
        mode,
    );
    let mut records = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert_eq!(records.len(), 1);
    records.remove(0)
}

#[trace(
    "FR-203-AC-42",
    "FR-875-AC-3",
    "FR-875-AC-4",
    "FR-875-AC-9",
    "FR-875-AC-10"
)]
#[test]
fn ordinary_untimed_on_each_settles_initial_findings_without_certificate_bytes() {
    let world = World::new_with_mode(
        &prob_world::link(
            "function q using v(x: Integer): Integer pure { 1 div x }\n\
             probabilistic Guard using inf on M under Even on each (k: M::Msg) \
             when (q(k.attempts) > 0) { probability >= 0.9 [ eventually holds(k.delivered) ] }\n\
             probabilistic Target using inf on M under every scheduler on each (k: M::Msg) \
             when (not k.delivered) { probability >= 0.9 [ eventually holds(q(k.attempts) > 0) ] }\n\
             probabilistic Miss using inf on M under Even on each (k: M::Msg) \
             when (not k.delivered) { probability <= 0.9 [ eventually holds(not k.delivered) ] }\n\
             probabilistic Holds using inf on M under every scheduler on each (k: M::Msg) \
             when (not k.delivered) { probability >= 0.9 [ eventually holds(not k.delivered) ] }",
        ),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let limits = ModelCheckLimits::default();
    let ordinary = |name| {
        let mut request = world.request(name, limits);
        request.limits.document.bytes = 1;
        settle_request_with_evidence(request, EvidenceMode::Off)
    };
    let checked = |name| settle(&world, name, limits);
    let root = crate::route::TestRoot::new();
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let wire = |record: fsl_analyze::analyze::AnalyzeRecord| {
        let mut output = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        serde_json::to_value(
            record
                .outcome_item(&world.package, &root.exec(), &mut output)
                .unwrap()
                .unwrap(),
        )
        .unwrap()
    };
    for claim in ["Guard", "Target", "Miss"] {
        let ordinary = ordinary(claim);
        let checked = checked(claim);
        assert!(matches!(
            ordinary.terminal().unwrap().value(),
            TerminalValue::Refuted
        ));
        assert!(!ordinary.probabilistic_replay_completed());
        let native = ordinary
            .native_probabilistic_witness()
            .expect("initial finding");
        let replay = &checked
            .probabilistic_counterexample
            .as_ref()
            .expect("independent replay");
        let reproduced = replay.found.evidence();
        assert_eq!(native.initial_key, reproduced.initial_key);
        assert_eq!(native.instance, reproduced.instance);
        assert!(matches!(native.paths.as_slice(), [path] if path.steps.is_empty()));
        assert!(native.subsystem.is_none());
        assert_eq!(wire(ordinary)["counterexample"], wire(checked)["counterexample"]);
    }
    fsl_engine_probabilistic::exact_probabilistic::reset_product_construction_counts();
    let ordinary = ordinary("Holds");
    let ordinary_work =
        fsl_engine_probabilistic::exact_probabilistic::product_construction_counts();
    eprintln!("QSL-5144 ordinary on-each item work: {ordinary_work:?}");
    assert_eq!(ordinary_work.graph_builds, 0);
    assert_eq!(ordinary_work.partitions, 0);
    assert_eq!(ordinary_work.solves, 0);

    let _ = fsl_replay_certificate_check::measurement_support::take_probability_graph_work_counts();
    let checked = checked("Holds");
    let checked_work =
        fsl_replay_certificate_check::measurement_support::take_probability_graph_work_counts();
    eprintln!("QSL-5144 checked on-each item work: {checked_work:?}");
    assert_eq!(checked_work.graph_builds, 2);
    assert_eq!(checked_work.partitions, 1);
    assert_eq!(checked_work.solves, 1);
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue {
            value,
            entries,
            reductions,
        },
        certification: Certification::Uncertified,
    } = ordinary.terminal().unwrap().value().native_value()
    else {
        panic!("ordinary immediate target: {:?}", ordinary.terminal());
    };
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue {
            value: checked_value,
            entries: checked_entries,
            reductions: checked_reductions,
        },
        certification: Certification::Certified,
    } = checked.terminal().unwrap().value().native_value()
    else {
        panic!("checked immediate target: {:?}", checked.terminal());
    };
    assert_eq!(value.value(), &ratio(1, 1));
    assert_eq!(value.value(), checked_value.value());
    assert_eq!(reductions, checked_reductions);
    assert!(matches!(
        entries.as_slice(),
        [entry] if entry.extremum == Some(fsl_replay::Extremum::Min)
    ));
    assert!(matches!(
        checked_entries.as_slice(),
        [entry] if entry.extremum.is_none()
    ));
    let ([ordinary_entry], [checked_entry]) = (entries.as_slice(), checked_entries.as_slice()) else {
        panic!("expected one ordinary and checked initial entry");
    };
    assert_eq!(ordinary_entry.value, checked_entry.value);
    assert_eq!(ordinary_entry.initial, checked_entry.initial);
    assert_eq!(ordinary_entry.binding, checked_entry.binding);
    assert_eq!(ordinary_entry.instance, checked_entry.instance);
    assert_eq!(ordinary_entry.initial, 0);
    assert!(ordinary_entry.instance.is_some());
    assert!(ordinary.exact_probabilistic.is_none());
}

#[test]
#[trace("FR-203-AC-1", "FR-203-AC-32")]
fn ordinary_exact_probability_retains_value_and_finding_without_evidence() {
    let world = World::new(&prob_world::link(CLAIMS));
    let run = |name, mode| settle_with_evidence(&world, name, ModelCheckLimits::default(), mode);
    let checked = run("Likely", EvidenceMode::Checked);
    let ordinary = run("Likely", EvidenceMode::Off);
    let TerminalValue::Proved {
        basis: checked_basis,
        certification: Certification::Certified,
    } = checked.terminal().unwrap().value().native_value()
    else {
        panic!("the checked result must carry a certified value");
    };
    let TerminalValue::Proved {
        basis: ordinary_basis,
        certification: Certification::Uncertified,
    } = ordinary.terminal().unwrap().value().native_value()
    else {
        panic!("the ordinary result must carry an uncertified value");
    };
    assert_eq!(ordinary_basis, checked_basis);
    assert!(checked.exact_probabilistic.is_some());
    assert!(ordinary.exact_probabilistic.is_none());

    let checked = run("Unlikely", EvidenceMode::Checked);
    let ordinary = run("Unlikely", EvidenceMode::Off);
    assert!(ordinary.native_probabilistic_witness().is_some());
    assert!(!ordinary.probabilistic_replay_completed());
    let root = crate::route::TestRoot::new();
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let wire = |record: fsl_analyze::analyze::AnalyzeRecord| {
        let mut output = crate::analyze_cli_support::output_admission_for_limits(&limits);
        let item = record
            .outcome_item(&world.package, &root.exec(), &mut output)
            .unwrap()
            .unwrap();
        serde_json::to_value(item).unwrap()
    };
    assert_eq!(
        wire(ordinary)["counterexample"],
        wire(checked)["counterexample"]
    );
}

#[trace("FR-203-AC-10", "FR-203-AC-12")]
#[test]
fn ordinary_step_quantiles_settle_vacuity_and_conditional_mass() {
    let world = World::new(&prob_world::link(
        "probabilistic Vacuous using ev on M over (m: M::Msg) under Even on origin \
         { quantile 0.5 of (steps from holds(false) until holds(m.delivered) within 2) <= 2 }\n\
         probabilistic Active using ev on M over (m: M::Msg) under Even on origin \
         { quantile 0.5 of (steps from holds(true) until holds(m.delivered) within 2) >= 0 }",
    ));
    for (claim, expected) in [("Vacuous", None), ("Active", Some(ratio(0, 1)))] {
        let record = settle_with_evidence(
            &world,
            claim,
            ModelCheckLimits::default(),
            EvidenceMode::Off,
        );
        let terminal = record.terminal().expect("the quantile settles");
        let TerminalValue::Proved {
            basis,
            certification: Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("ordinary quantile {claim}: {terminal:?}");
        };
        match (basis, expected) {
            (ProofBasis::Exhaustive, None) => {}
            (ProofBasis::ExactValue { value, entries, .. }, Some(expected)) => {
                assert_eq!(value.value(), &expected);
                assert_eq!(entries.len(), 1);
            }
            _ => panic!("unexpected basis for {claim}: {basis:?}"),
        }
        assert!(terminal.exact_certificate_document().is_none());
    }
}

/// A refuted exact item settles with its counterexample, and the package-owner
/// route refutes the Link claim the same way.
#[trace("FR-203-AC-32")]
#[test]
fn witness_replay_settles_refuted_with_its_counterexample() {
    let world = World::new(&prob_world::coin(WORK_REFUTATION));
    let complete_record = settle(&world, "WorkRefutation", ModelCheckLimits::default());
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
    assert!(
        package_record.probabilistic_counterexample.is_some(),
        "source route produces the Link counterexample"
    );
}

/// The admitted search supplies the original path to independent replay.
#[trace("FR-203-AC-33", "FR-196-AC-5")]
#[test]
fn one_budgeted_search_settles_undefined_with_replayed_evidence() {
    let claim = "probabilistic Dropped using ev on M over (c: M::Coin) under Even on origin \
        { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    let world = World::new(&prob_world::coin(claim));
    fsl_engine_probabilistic::exact_probabilistic::reset_product_construction_counts();
    let complete_record = settle(&world, "Dropped", ModelCheckLimits::default());
    let counts = fsl_engine_probabilistic::exact_probabilistic::product_construction_counts();
    assert_eq!(counts.graph_builds, 1, "{counts:?}");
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
        fsl_engine_probabilistic::exact_probabilistic::reset_product_construction_counts();
        let record = settle(
            world,
            claim,
            ModelCheckLimits {
                limits: ExplorationLimits::default().with_max_states(1),
                ..ModelCheckLimits::default()
            },
        );
        let work = fsl_engine_probabilistic::exact_probabilistic::product_construction_counts();
        eprintln!("QSL-5144 partial product {claim} work: {work:?}");
        assert_eq!(work.graph_builds, 1, "partial {claim}: {work:?}");
        assert_eq!(work.partitions, 0, "partial {claim}: {work:?}");
        assert_eq!(work.solves, 0, "a partial product does not enter the solver: {work:?}");
        if !matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(IncompleteCause::Stopped { stop }))
                if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                    && stop.bound == Some(1)
                    && stop.needed.is_none()
        ) {
            wrong.push(format!("{claim}: {:?}", record.settlement));
        }
        assert!(record.exact_probabilistic.is_none(), "{claim}");
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[trace("FR-1042-AC-11", "FSpec-FR-411-AC-8")]
#[test]
fn ordinary_partial_reachability_keeps_the_rejecting_completion_lower_bound() {
    let world = World::new(&prob_world::link(
        "probabilistic Partial using inf on M over (m: M::Msg) under every scheduler on origin \
         { probability >= 0.7 [ eventually holds(m.delivered) ] }",
    ));
    let record = settle_with_evidence(
        &world,
        "Partial",
        ModelCheckLimits {
            limits: ExplorationLimits::default().with_max_states(3),
            ..ModelCheckLimits::default()
        },
        EvidenceMode::Off,
    );
    let terminal = record.terminal().expect("the partial claim settles");
    let TerminalValue::Proved {
        basis: ProofBasis::ValueBounds {
            lower,
            upper: fsl_replay::ExactBound::Finite(upper),
            exploration: fsl_replay::BoundsExploration::Partial,
            entries,
            ..
        },
        certification: Certification::Uncertified,
    } = terminal.value().native_value() else {
        panic!("ordinary partial reachability: {terminal:?}");
    };
    assert_eq!(lower.value(), &ratio(4, 5));
    assert_eq!(upper.value(), &ratio(1, 1));
    assert_eq!(entries.len(), 1);
    assert!(terminal.exact_certificate_document().is_none());
}

#[trace("FR-203-AC-8", "FR-203-AC-9", "FSpec-FR-411-AC-8")]
#[test]
fn ordinary_partial_formula_uses_the_rejecting_completion_without_evidence() {
    let world = World::new(&prob_world::link(
        "probabilistic Partial using ev on M over (m: M::Msg) under Even on origin \
         { probability >= 0.8 [ eventually[0,2] holds(m.delivered) ] }\n\
         probabilistic NeedsStates using ev on M over (m: M::Msg) under Even on origin \
         { probability >= 0.9 [ eventually[0,2] holds(m.delivered) ] }",
    ));
    let mut request = world.request("Partial", ModelCheckLimits::default());
    request.limits.model.limits.max_states = 3;
    request.limits.document.bytes = 1;
    let record = settle_request_with_evidence(request, EvidenceMode::Off);
    let terminal = record.terminal().expect("the bounded lower proof settles");
    let TerminalValue::Proved {
        basis:
            ProofBasis::ValueBounds {
                lower,
                upper: fsl_replay::ExactBound::Finite(upper),
                exploration: fsl_replay::BoundsExploration::Partial,
                entries,
                ..
            },
        certification: Certification::Uncertified,
    } = terminal.value().native_value()
    else {
        panic!("ordinary partial formula: {terminal:?}");
    };
    assert_eq!(lower.value(), &ratio(17, 20));
    assert_eq!(upper.value(), &ratio(1, 1));
    assert_eq!(entries.len(), 1);
    assert!(terminal.exact_certificate_document().is_none());

    let mut request = world.request("NeedsStates", ModelCheckLimits::default());
    request.limits.model.limits.max_states = 3;
    request.limits.document.bytes = 1;
    let record = settle_request_with_evidence(request, EvidenceMode::Off);
    let terminal = record.terminal().expect("an inconclusive lower proof stops");
    assert!(matches!(
        terminal.value().incomplete_cause(),
        Some(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                && stop.bound == Some(3)
    ));
}

#[trace("FR-1042-AC-11", "FSpec-FR-411-AC-8")]
#[test]
fn ordinary_partial_step_quantile_retains_shifted_bounds() {
    let world = World::new(&prob_world::link(
        "probabilistic Partial using ev on M over (m: M::Msg) under every scheduler on origin \
         { quantile 0.5 of (steps from holds(true) until holds(m.delivered) within 4) <= 2 }",
    ));
    let limits = ModelCheckLimits {
        limits: ExplorationLimits::default().with_max_states(3),
        ..ModelCheckLimits::default()
    };
    let native = settle_with_evidence(&world, "Partial", limits, EvidenceMode::Off);
    let checked = settle(&world, "Partial", limits);
    let terminal = native.terminal().expect("the partial quantile settles");
    let TerminalValue::Proved {
        basis:
            basis @ ProofBasis::ValueBounds {
                upper: fsl_replay::ExactBound::Finite(upper),
                exploration: fsl_replay::BoundsExploration::Partial,
                ..
            },
        certification: Certification::Uncertified,
    } = terminal.value().native_value()
    else {
        panic!("ordinary partial step quantile: {terminal:?}");
    };
    let TerminalValue::Proved {
        basis: checked_basis,
        certification: Certification::Certified,
    } = checked
        .terminal()
        .expect("the checked quantile settles")
        .value()
        .native_value()
    else {
        panic!("checked partial step quantile: {:?}", checked.terminal());
    };
    assert_eq!(upper.value(), &ratio(1, 2));
    assert_eq!(basis, checked_basis);
    assert!(terminal.exact_certificate_document().is_none());
}

#[trace("FR-203-AC-42", "FR-1042-AC-11", "FSpec-FR-411-AC-8")]
#[test]
fn ordinary_partial_accumulating_reward_retains_checked_lower_bounds() {
    let mut link = prob_world::link(
        "probabilistic Event using ev on M over (m: M::Msg) under Even on origin \
         { probability >= 0.7 [accumulate cost from holds(true) until holds(m.delivered) within 4 <= 2] }\n\
         probabilistic Quantile using ev on M over (m: M::Msg) under every scheduler on origin \
         { quantile 0.5 of (accumulate cost from holds(true) until holds(m.delivered) within 4) <= 2 }\n\
         probabilistic TooCheap using ev on M over (m: M::Msg) under every scheduler on origin \
         { probability >= 0.1 [accumulate cost from holds(true) until holds(m.delivered) within 4 <= 1] }",
    );
    link.body = link
        .body
        .replace("reward cost on Msg::send_a = 1;", "reward cost on Msg::send_a = 2;")
        .replace("reward cost on Msg::send_b = 1;", "reward cost on Msg::send_b = 2;");
    let world = World::new(&link);
    let limits = ModelCheckLimits {
        limits: ExplorationLimits::default().with_max_states(3),
        ..ModelCheckLimits::default()
    };
    for (claim, expected_lower, expected_upper) in [
        ("Event", ratio(17, 20), ratio(1, 1)),
        ("Quantile", ratio(3, 10), ratio(1, 2)),
    ] {
        let mut request = world.request(claim, limits);
        request.limits.document.bytes = 1;
        let ordinary = settle_request_with_evidence(request, EvidenceMode::Off);
        let checked = settle(&world, claim, limits);
        let terminal = ordinary
            .terminal()
            .expect("the partial reward measure settles");
        let TerminalValue::Proved {
            basis:
                basis @ ProofBasis::ValueBounds {
                    lower,
                    upper: fsl_replay::ExactBound::Finite(upper),
                    exploration: fsl_replay::BoundsExploration::Partial,
                    ..
                },
            certification: Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("ordinary partial reward measure {claim}: {terminal:?}");
        };
        let checked = checked
            .terminal()
            .expect("the checked partial reward measure settles");
        let TerminalValue::Proved {
            basis: checked_basis,
            certification: Certification::Certified,
        } = checked.value().native_value()
        else {
            panic!("checked partial reward measure {claim}: {checked:?}");
        };
        assert_eq!(lower.value(), &expected_lower, "{claim}");
        assert_eq!(upper.value(), &expected_upper, "{claim}");
        assert_eq!(basis, checked_basis, "{claim}");
        assert!(terminal.exact_certificate_document().is_none());
    }
    for mode in [EvidenceMode::Off, EvidenceMode::Checked] {
        let record = settle_with_evidence(&world, "TooCheap", limits, mode);
        assert!(
            matches!(
                record.terminal().unwrap().value().native_value(),
                TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                    if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                        && stop.bound == Some(3)
            ),
            "the partial event cannot establish its bound: {record:?}"
        );
    }
}

#[trace("FR-1042-AC-11", "FR-1042-AC-25")]
#[test]
fn ordinary_partial_expected_reward_keeps_omitted_draw_cost() {
    let world = World::new(&prob_world::link(
        "probabilistic Workload using inf on M over (m: M::Msg) under Even on origin \
         { expected accumulate cost until holds(m.delivered) >= 1 }\n\
         probabilistic Schedulers using inf on M over (m: M::Msg) under every scheduler on origin \
         { expected accumulate cost until holds(m.delivered) >= 1 }",
    ));
    for claim in ["Workload", "Schedulers"] {
        let limits = ModelCheckLimits {
            limits: ExplorationLimits::default().with_max_states(1),
            ..ModelCheckLimits::default()
        };
        let ordinary = settle_with_evidence(&world, claim, limits, EvidenceMode::Off);
        let terminal = ordinary.terminal().expect("the partial reward settles");
        let TerminalValue::Proved {
            basis:
                ProofBasis::ValueBounds {
                    lower,
                    upper: fsl_replay::ExactBound::Infinity,
                    exploration: fsl_replay::BoundsExploration::Partial,
                    ..
                },
            certification: Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("ordinary partial expected reward {claim}: {terminal:?}");
        };
        assert_eq!(lower.value(), &ratio(1, 1));
        assert!(terminal.exact_certificate_document().is_none());
    }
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
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                && stop.bound == Some(1)
                && stop.needed.is_none()
    ));
    assert!(record.exact_probabilistic.is_none());
}

#[trace("TC-763", "FR-203-AC-2")]
#[test]
fn cancellation_settles_incomplete_without_evidence() {
    let world = World::new(&prob_world::link(CLAIMS));
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let run = |cancel: &Cancel| {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            RequestIndex::new(0),
            world.request("Likely", ModelCheckLimits::default()),
            crate::route::value_limits(),
        );
        {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![item],
                cancel,
                &crate::route::TestRoot::with_cancel(cancel).exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0)
    };
    let completed = run(&Cancel::new());
    assert!(
        completed.exact_probabilistic.is_some(),
        "the positive control must prove the claim"
    );
    let requested = Cancel::new();
    requested.cancel(CancelCause::Requested);
    for (fixture, cause) in [
        (
            FixtureContext::new().with_cancel(requested),
            CancelCause::Requested,
        ),
        (FixtureContext::new().with_deadline(), CancelCause::Deadline),
    ] {
        let record = run(fixture.bounds().cancel());
        assert!(
            matches!(record.terminal().expect("a terminal record").value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == (if cause == CancelCause::Deadline {
                    fsl_foundation::stop_record::StopCause::Deadline
                } else {
                    fsl_foundation::stop_record::StopCause::Cancelled
                }))
        );
        assert!(
            record.exact_probabilistic.is_none(),
            "a cancelled item cannot provide proof evidence"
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
            crate::route::value_limits(),
        );
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![item],
                &cancel,
                &crate::route::TestRoot::with_cancel(&cancel).exec(),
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
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == (if source == CancelCause::Deadline {
                    fsl_foundation::stop_record::StopCause::Deadline
                } else {
                    fsl_foundation::stop_record::StopCause::Cancelled
                }))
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
        crate::route::value_limits(),
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = {
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(record.exact_probabilistic.is_none());
    let terminal = record.terminal().expect("a terminal record");
    assert!(record.probabilistic_counterexample.is_none());
    let outcome = fsl_replay::OutcomeItem::wire_from_terminal_using(
        terminal,
        &mut output_admission,
        &fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage()),
    )
    .expect("the inconclusive outcome serializes");
    assert_eq!(outcome["result"], "inconclusive");
    assert!(outcome.get("measured").is_none(), "{outcome}");
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model admits");
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Likely")).unwrap();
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
    let outcome = fsl_replay::OutcomeItem::wire_from_terminal_using(
        terminal,
        &mut output_admission,
        &fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage()),
    )
    .unwrap();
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
        crate::route::value_limits(),
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = {
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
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
    let outcome = fsl_replay::OutcomeItem::wire_from_terminal_using(
        terminal,
        &mut output_admission,
        &fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage()),
    )
    .unwrap();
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
        .checked_copy(fixture_bounds(), fixture_storage())
        .expect("the certificate copies within fixture limits");
    assert!(certificate.values.len() > 1);
    let subject = world.checker();
    let item = claim_identity(world.claim("Likely")).unwrap();
    let check = |certificate: &fsl_replay::ExactProbabilityCertificate| {
        use fsl_replay_certificate_check::probability_certificate::{
            ExactGraphLimits, ProbabilityBounds, ProbabilityCheck,
        };
        let cancel = Cancel::new();
        let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        );
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let check = ProbabilityCheck::start(&bounds);
        subject
            .check_exact_reachability(
                world.package.checked().probabilistic_model().claims(),
                &item,
                certificate,
                ExactGraphLimits {
                    max_states: 128,
                    max_edges: 1024,
                },
                &cancel,
                &check,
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
                state_edge_visits: fsl_analyze::exact_probabilistic::ExactProbLimits::default()
                    .max_state_edge_visits,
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
        let item = exact_probabilistic_item_tampered(
            RequestIndex::new(0),
            request,
            move |_| {
                observed.store(true, Ordering::Relaxed);
            },
            crate::route::value_limits(),
        );
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &engines,
                vec![item],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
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
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some(expected.setting()) && stop.bound == Some(0) && stop.needed.is_none()));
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
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model admits");
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Likely"))
        .expect("the claim has an over");
    let model = system
        .state_key(
            &system
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &crate::route::TestRoot::new().exec(),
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
    let model = prob_world::link(
        "probabilistic Likely using ev on M over (m: M::Msg) under Even on origin \
         { quantile 0.5 of (steps from holds(true) until holds(m.delivered) within 2) <= 2 }",
    );
    let single = World::with_objects(&model, &["m"]);
    let control = settle(&single, "Likely", ModelCheckLimits::default());
    assert!(matches!(
        control.terminal().expect("a checked quantile").value(),
        TerminalValue::Proved { .. }
    ));
    let several = World::with_objects(&model, &["m", "n"]);
    let record = settle(&several, "Likely", ModelCheckLimits::default());
    let terminal = record.terminal().expect("a binding refusal");
    assert!(matches!(terminal.value(), TerminalValue::Unsupported(_)));
    let detail = terminal
        .disposition_detail()
        .expect("the typed binding refusal");
    assert_eq!(detail["form"], "over-binding");
}

#[test]
fn a_rejected_check_builds_no_proved_record() {
    let rejected = ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
        rule: ProbabilityCertificateRule::InequalityFails,
        at: ProbabilityCertificateLocus::Member("values"),
    });
    let fixture = FixtureContext::new();
    assert!(TerminalRecord::proved_by_exact_certificate(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-5"),
        &rejected,
        None,
        None,
        &fixture.exec(),
    )
    .expect("bounded settlement")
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
    copy_undefined_witness(world, witness)
}

/// Copy replayed evidence through the bounded model and number constructors.
fn copy_undefined_witness(
    world: &World,
    witness: &fsl_replay::ProbabilityUndefinedWitness,
) -> fsl_replay::ProbabilityUndefinedWitness {
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the undefined witness subject admits");
    copy_undefined_with_system(&system, witness)
}

pub(crate) fn copy_undefined_with_system(
    system: &ModelSystem<'_>,
    witness: &fsl_replay::ProbabilityUndefinedWitness,
) -> fsl_replay::ProbabilityUndefinedWitness {
    let context = FixtureContext::new();
    let site = &witness.evaluation.site;
    fsl_replay::ProbabilityUndefinedWitness {
        path: crate::statistical_witness_support::copy_witness_with_system(system, &witness.path),
        evaluation: fsl_replay::UndefinedEvaluation {
            site: fsl_replay::UndefinedSite {
                position: site.position,
                state_key: site.state_key.clone(),
                locus: site.locus.clone(),
                transition: site.transition.as_ref().map(|transition| {
                    system
                        .clone_transition_within(
                            transition,
                            Default::default(),
                            context.bounds(),
                            context.storage(),
                        )
                        .expect("the transition copies within fixture bounds")
                }),
                time: site.time.as_ref().map(|time| {
                    Box::new(fsl_replay::TimedPoint {
                        stamp: time.stamp.fixture_copy(),
                        clocks: time
                            .clocks
                            .iter()
                            .map(FixtureCheckedCopy::fixture_copy)
                            .collect(),
                    })
                }),
            },
            cause: witness.evaluation.cause.clone(),
        },
        product_state: witness.product_state.clone(),
    }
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
    let mut forged = copy_undefined_witness(&world, &witness);
    forged.evaluation.site.position = 0;
    assert!(matches!(
        replay(&forged),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let mut forged = copy_undefined_witness(&world, &witness);
    forged.evaluation.cause =
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero);
    assert!(matches!(
        replay(&forged),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let mut forged = copy_undefined_witness(&world, &witness);
    forged.product_state = forged.path.initial_key.clone();
    assert!(matches!(
        replay(&forged),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let mut forged = copy_undefined_witness(&world, &witness);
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
    let mut named = copy_undefined_witness(&world, &witness);
    let fixture = FixtureContext::new();
    let binding = named.path.binding.as_ref().expect("the claim binds `c`");
    named.path.instance = Some(bounded_object_reference(
        binding,
        fixture.bounds(),
        fixture.storage(),
    ));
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
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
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
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let workload_decl = system.input().probabilistic.workload("Even").unwrap();
    let returning = system.weighted_steps(&initial, workload_decl, &mut crate::route::TestRoot::new().exec()).unwrap().unwrap().into_iter().find(|step| matches!(step.random.as_slice(), [filament_exact::Value::Integer(value)] if value == &fixture_integer_value(1))).unwrap();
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
    repeated.path.scheduler =
        crate::statistical_witness_support::copy_witness_with_system(&system, &every.path)
            .scheduler;
    assert!(matches!(
        replay(&repeated),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let keep = system
        .actions(&initial, &mut crate::route::TestRoot::new().exec())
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
            crate::route::value_limits(),
        );
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &Engines::fsl().unwrap(),
                vec![item],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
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
    for mut wrong in [copy_undefined_witness(&world, &every), bounded] {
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
    for budget in ["expansion", "storage", "paths"] {
        let mut request = world.request("Dropped", ModelCheckLimits::default());
        match budget {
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
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &Engines::fsl().unwrap(),
                vec![exact_probabilistic_item(
                    RequestIndex::new(0),
                    request,
                    crate::route::value_limits(),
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
                record.terminal().expect("stopped terminal").value(),
                TerminalValue::Incomplete(IncompleteCause::Stopped { .. })
            ),
            "{budget}: {record:?}"
        );
        assert!(record.probabilistic_counterexample.is_none(), "{budget}");
        assert!(record.exact_probabilistic.is_none(), "{budget}");
    }
    for budget in ["expansion"] {
        let mut input = world.subject_input();
        match budget {
            "expansion" => input.limits.expansion.max_candidates = 0,
            _ => unreachable!(),
        }
        let expansion = input.limits.expansion;
        let replay_subject = fsl_replay::ProbabilityCheckSubject::from_checked(
            &world.package,
            input,
            &mut crate::route::TestRoot::new().exec(),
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
                meter: fixture_bounds().limits(),
            },
            &FixtureContext::new().exec(),
        )
        .expect("the fixture native construction succeeds");
        assert!(
            matches!(
                (budget, settled.value()),
                (
                    "expansion",
                    TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                )
                    if stop.setting == Some(ModelCheckLimit::MaxCandidates.setting())
                        && stop.bound == Some(0)
                        && stop.needed.is_none()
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
    let result = run(&stopped, &Cancel::new());
    assert!(
        matches!(
            &result,
            Err(ProbabilityWitnessError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                    && record.setting.as_deref() == Some("exact_prob.storage_bytes")
                    && record.bound == Some(0)
        ),
        "{result:?}"
    );
    assert!(matches!(
        run(&limits, &Cancel::new()),
        Ok(ProbabilityWitnessReplay::Reproduced(_))
    ));
    let requested = Cancel::new();
    requested.cancel(CancelCause::Requested);
    for (fixture, cause) in [
        (
            FixtureContext::new().with_cancel(requested),
            CancelCause::Requested,
        ),
        (FixtureContext::new().with_deadline(), CancelCause::Deadline),
    ] {
        assert!(
            matches!(run(&limits, fixture.bounds().cancel()), Err(ProbabilityWitnessError::Graph(ExactProbabilityGraphError::Cancelled(found))) if found == cause)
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
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let claim = world.claim(name);
    witness.path.item = claim_identity(claim).unwrap();
    let binding = crate::prob_world::fixture_claim_binding(&system, claim);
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
            .state_predicates(
                state,
                &[(predicate, reference)],
                &mut crate::route::TestRoot::new().exec(),
            )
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
                &crate::route::TestRoot::new().exec(),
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
        let mut forged = copy_undefined_witness(&world, &witness);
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
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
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
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::route::TestRoot::new().exec(),
            )
            .unwrap(),
        system
            .state_key(
                &expected.initial,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::route::TestRoot::new().exec(),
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
    let binding = crate::prob_world::fixture_claim_binding(system, claim);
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
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &crate::route::TestRoot::new().exec(),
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
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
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
        state_edge_visits: fsl_analyze::exact_probabilistic::ExactProbLimits::default()
            .max_state_edge_visits,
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
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let subject = world.checker();
    let key = external_always_initial_key(&world, &system);
    let identity = claim_identity(world.claim("External")).unwrap();
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("External"));
    let witness = fsl_replay::ProbabilisticCounterexample {
        item: identity.clone(),
        binding: binding.map(|binding| binding.reference),
        instance: None,
        initial: system
            .try_initial(&mut crate::route::TestRoot::new().exec())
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
    let item =
        exact_probabilistic_item(RequestIndex::new(0), request, crate::route::value_limits());
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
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
    let fixture = FixtureContext::new();
    let exact = ratio(9_999_999, 10_000_000)
        .pow(
            &fixture_integer_value(1000),
            fixture.bounds(),
        )
        .expect("positive integer exponent");
    assert!(!fixture_less(&exact, lower.value()) && !fixture_less(upper.value(), &exact));
    assert!(fixture_less(&ratio(999, 1000), lower.value()));
    assert!(
        !fixture_less(
            &fixture_rational(2 * 1001, 1_i128 << 64),
            &fixture_sub(upper.value(), lower.value())
        ),
        "the interval is no wider than FR-197-AC-3's"
    );
    assert_eq!(entries.len(), 1);
    assert!(matches!(
        &entries[0].value,
        ExactOrBounds::Bounds { lower: l, upper: fsl_replay::ExactBound::Finite(u) }
            if l == lower && u == upper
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
    let item =
        exact_probabilistic_item(RequestIndex::new(0), request, crate::route::value_limits());
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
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
    let limits = fsl_replay::ProbabilityDocumentLimits::for_interval(&request_limits);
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
    let item = exact_probabilistic_item_tampered(
        RequestIndex::new(0),
        request,
        tamper,
        crate::route::value_limits(),
    );
    {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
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
        .find(|entry| {
            fixture_less(&ratio(0, 1), &entry.value) && fixture_less(&entry.value, &ratio(1, 1))
        })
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
                fixture_mul(&fixture_add(&entry.value, &ratio(1, 1)), &ratio(1, 2))
            } else {
                fixture_mul(&entry.value, &ratio(1, 2))
            };
            *touched.borrow_mut() = Some(entry.state.clone());
        });
        let key = touched.borrow().clone().expect("a tampered state");
        assert!(
            matches!(
                record.terminal().expect("a terminal record").value().native_value(),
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
            entry.value = fixture_mul(&fixture_add(&entry.value, &ratio(1, 1)), &ratio(1, 2));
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
    let item =
        exact_probabilistic_item(RequestIndex::new(0), request, crate::route::value_limits());
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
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
    let limits = fsl_replay::ProbabilityDocumentLimits::for_interval(&request_limits);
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
            ProbabilityDocumentLimits::for_exact(&request).scalar_bits,
            rational,
            "an exact document keeps max_rational_bits"
        );
        assert_eq!(
            ProbabilityDocumentLimits::for_interval(&request).scalar_bits,
            widened
        );
        assert_eq!(
            ProbabilityDocumentLimits::interval_scalar_setting(&request),
            setting
        );
    }
}

/// FR-281 "Engine refusals": a document-storage budget or a cancel that stops a
/// refutation is `incomplete`, at every size, never
/// `unsupported`/`not-yet-implemented` and never a fault. This guard also passes
/// before the QSL-2850 change: its fault exits need fault injection.
#[trace("TC-763", "FR-281-AC-6")]
#[test]
fn a_refutation_settles_refuted_or_incomplete_under_storage_bounds_and_cancellation() {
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
        let item =
            exact_probabilistic_item(RequestIndex::new(0), request, crate::route::value_limits());
        let root = crate::route::TestRoot::with_cancel(cancel);
        let context = root.exec();
        {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![item],
                cancel,
                &context,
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
                record
                    .terminal()
                    .expect("a terminal record")
                    .value()
                    .native_value(),
                TerminalValue::Refuted | TerminalValue::Incomplete(_)
            ),
            "{what}: {record:#?}"
        );
        assert!(
            record.exact_probabilistic.is_none(),
            "{what}: a stopped refutation has no exact proof evidence"
        );
        if matches!(
            record
                .terminal()
                .expect("a terminal record")
                .value()
                .native_value(),
            TerminalValue::Incomplete(_)
        ) {
            assert!(
                record.probabilistic_counterexample.is_none(),
                "{what}: a stopped run cannot expose partial witness evidence"
            );
        }
    };
    let live = FixtureContext::new();
    let control = run(None, live.bounds().cancel());
    assert!(
        matches!(
            control
                .terminal()
                .expect("a terminal record")
                .value()
                .native_value(),
            TerminalValue::Refuted
        ),
        "the positive control refutes"
    );
    let mut stopped = 0_u32;
    for bytes in [0_u64, 1, 16, 64, 256, 1024, 4096, 16_384, 65_536] {
        let record = run(Some(bytes), &Cancel::new());
        settled_or_stopped(&record, &format!("storage {bytes}"));
        stopped += u32::from(matches!(
            record
                .terminal()
                .map(|terminal| terminal.value().native_value()),
            Some(TerminalValue::Incomplete(_))
        ));
    }
    assert!(stopped > 0, "some storage budget must stop the replay");
    let requested = Cancel::new();
    requested.cancel(CancelCause::Requested);
    for (fixture, cause) in [
        (
            FixtureContext::new().with_cancel(requested),
            CancelCause::Requested,
        ),
        (FixtureContext::new().with_deadline(), CancelCause::Deadline),
    ] {
        let record = run(None, fixture.bounds().cancel());
        assert!(matches!(
            record.terminal().expect("pre-cancelled terminal").value().native_value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == (if cause == CancelCause::Deadline {
                    fsl_foundation::stop_record::StopCause::Deadline
                } else {
                    fsl_foundation::stop_record::StopCause::Cancelled
                })
        ));
        assert!(record.probabilistic_counterexample.is_none());
        assert!(record.exact_probabilistic.is_none());
    }
}
