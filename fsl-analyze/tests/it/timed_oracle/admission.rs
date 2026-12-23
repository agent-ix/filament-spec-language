// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-038 RL-7: each row of the route admission table, given to EN-5 and to
//! the certificate checker, with the route each must give written here by
//! hand (FR-921-AC-5), and the TC-374 subjects whose integer-time reading
//! gives a false verdict.

use filament_checked::key::DeclarationKey;
use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::claim_identity;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, AnalyzeRecord, Engines};
use fsl_analyze::exact_probabilistic::{ExactProbLimits, ProductRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{PopulationUniverse, RegionCause};
use fsl_foundation::RequestIndex;
use fsl_replay::{
    ExactProbabilityCertificate, ExactProbabilityGraphError, IncompleteCause,
    ProbabilityDocumentError, ProbabilityDocumentLimits, TerminalValue, TimedProbabilityRoute,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_semantics::check::capability_wire;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::models::PROFILES;
use super::models::{self, every, under};
use crate::timed_world::{self, World, DENSE};

fn model(clocks: &[&str], operations: &[(&str, &[&str])], body: &str) -> World {
    timed_world::world(
        &timed_world::document(clocks, operations),
        PROFILES,
        &format!("{DENSE}{body}"),
    )
}

/// TC-374's `Overtake`: `a` and `c` have given delays, `b` and `d` are free.
/// `DDone` is `late`. On dense time its maximum is 1, at integer times 1/2.
pub(super) fn overtake(claims: &str) -> World {
    model(
        &["x"],
        &[
            ("a", &["phase"]),
            ("b", &["phase"]),
            ("c", &["phase"]),
            ("d", &["phase", "late"]),
        ],
        &format!(
            "pre A using v on M::Call::a {{ self.phase = 0 }}\n\
             post DidA using v on M::Call::a {{ self.phase = 1 }}\n\
             delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
             pre B using v on M::Call::b {{ self.phase = 0 }}\n\
             post DidB using v on M::Call::b {{ self.phase = 2 }}\n\
             pre C using v on M::Call::c {{ self.phase = 2 }}\n\
             post DidC using v on M::Call::c {{ self.phase = 3 }}\n\
             delay M::Call::c ~ discrete {{ 1 ms: 1 }};\n\
             pre D using v on M::Call::d {{ self.phase = 2 and self.x >= 1 ms }}\n\
             post DidD using v on M::Call::d {{ self.phase = 3 and self.late = true }}\n\
             workload W on M {{ weight Call::a = 1; weight Call::b = 1; weight Call::c = 1; weight Call::d = 1; }}\n\
             {claims}"
        ),
    )
}

/// TC-374's `Pinch`: `first` runs at `t` in [0, 1] ms and only `t` 0 or 1
/// reaches `Done` (`late`); every other `t` time-locks, so the maximum
/// expected elapsed time is infinite on dense time and 1 ms at integer times.
fn pinch(claims: &str) -> World {
    model(
        &["x", "z"],
        &[
            ("first", &["phase", "z"]),
            ("low", &["phase", "late"]),
            ("high", &["phase", "late"]),
        ],
        &format!(
            "pre First using v on M::Call::first {{ self.phase = 0 }}\n\
             post FirstDone using v on M::Call::first {{ self.phase = 1 and self.z = 0 ms }}\n\
             pre Low using v on M::Call::low {{ self.phase = 1 and self.x <= 0 ms }}\n\
             post LowDone using v on M::Call::low {{ self.phase = 2 and self.late = true }}\n\
             pre High using v on M::Call::high {{ self.phase = 1 and self.x >= 1 ms }}\n\
             post HighDone using v on M::Call::high {{ self.phase = 2 and self.late = true }}\n\
             time invariant Start when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
             time invariant Mid when {{ self.phase = 1 }} {{ self.z <= 0 ms }}\n\
             {claims}"
        ),
    )
}

/// TC-374's `FairLoop`: `spin` (the vector's `loop`) resets `x` while
/// `x <= 1 ms` and `leave` (its `t`) sets `late` once `x >= 1 ms`. Under
/// `fair strong leave` the dense minimum of reaching `late` is 0.
fn fair_loop(claims: &str) -> World {
    model(&["x"], FAIR_LOOP_OPERATIONS, &fair_loop_body(claims))
}

const FAIR_LOOP_OPERATIONS: &[(&str, &[&str])] = &[("spin", &["x"]), ("leave", &["late"])];

fn fair_loop_body(claims: &str) -> String {
    format!(
        "pre Spin using v on M::Call::spin {{ not self.late and self.x <= 1 ms }}\n\
             post Spun using v on M::Call::spin {{ self.x = 0 ms }}\n\
             pre Leave using v on M::Call::leave {{ not self.late and self.x >= 1 ms }}\n\
             post Left using v on M::Call::leave {{ self.late = true }}\n\
             time invariant Stay when {{ not self.late }} {{ self.x <= 1 ms }}\n\
             {claims}"
    )
}

/// An unbounded claim, which the infinite-trace profile reads.
fn unbounded(name: &str, scheduler: &str, form: &str) -> String {
    format!("probabilistic {name} using inf on M over (c: M::Call) {scheduler} on origin {{ {form} }}\n")
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn settle(world: &World, claim: &str) -> (AnalyzeRecord, fsl_foundation::budget::OutputAdmission) {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let request = ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim: crate::claims::claim_ref(world.package.checker_record(), claim),
        limits: ExactProbLimits::default(),
    };
    let analysis_request = request;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item =
        exact_probabilistic_item(RequestIndex::new(0), analysis_request, output_limits.value);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    (record, output_admission)
}

fn checker(world: &World, claim: &str) -> Result<TimedProbabilityRoute, ProbabilityDocumentError> {
    world.checker().timed_certificate_route(
        crate::claims::claim_ref(world.package.checker_record(), claim).claim(),
        ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 16_000_000,
            states: 4096,
            edges: 65_536,
            scalar_bits: 128,
            state_edge_visits: fsl_replay::ProbabilityDocumentLimits::for_exact(
                &ExactProbLimits::default(),
            )
            .state_edge_visits,
        },
        &Cancel::new(),
    )
}

/// EN-5 stops the claim `incomplete` naming `cause`, and the checker admits
/// no certificate route for it.
fn assert_region_not_built(world: &World, claim: &str, cause: RegionCause) {
    let (record, mut _record_output_owner) = settle(world, claim);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(
                IncompleteCause::RouteUnavailableRegionMdp
            ))
        ),
        "{claim}: {record:#?}"
    );
    assert_eq!(record.region_cause, Some(cause), "{claim}");
    assert!(record.exact_probabilistic.is_none(), "{claim}");
    let outcome = record
        .outcome_item(
            &world.package,
            &crate::route::TestRoot::new().exec(),
            &mut _record_output_owner,
        )
        .expect("the analysis has a terminal outcome")
        .expect("the route-unavailable result spells without evidence");
    let wire = serde_json::to_value(outcome).expect("the incomplete outcome serializes");
    assert_eq!(
        wire["cause"],
        serde_json::json!({"kind": "route-unavailable", "reason": "region-mdp"}),
        "{claim}: the required exact route's incomplete cause reaches the analyze result"
    );
    let found = checker(world, claim);
    assert!(
        matches!(found, Err(ProbabilityDocumentError::ObjectiveMismatch)),
        "{claim}: {found:?}"
    );
}

/// EN-5 reads the claim over digital clocks and proves it, and the checker
/// gives the digital route.
/// EN-5 does not leave digital clocks for the claim, and the checker gives the
/// digital route.
fn assert_digital(world: &World, claim: &str) {
    let (record, mut _record_output_owner) = settle(world, claim);
    assert_eq!(record.region_cause, None, "{claim}: {record:#?}");
    let found = checker(world, claim);
    assert!(
        matches!(found, Ok(TimedProbabilityRoute::Digital)),
        "{claim}: {found:?}"
    );
}

fn assert_digital_proof(world: &World, claim: &str) {
    let (record, mut _record_output_owner) = settle(world, claim);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved { .. })
        ),
        "{claim}: {record:#?}"
    );
    assert_eq!(record.region_cause, None, "{claim}");
    let found = checker(world, claim);
    assert!(
        matches!(found, Ok(TimedProbabilityRoute::Digital)),
        "{claim}: {found:?}"
    );
}

#[trace("FSpec-TC-374", "FSpec-FR-421-AC-10")]
#[trace("FSpec-FR-331-AC-74")]
#[trace("FR-204-AC-60")]
#[test]
fn overtake_mixed_delays_are_not_read_at_integer_times() {
    let world = overtake(&unbounded(
        "Overtake",
        "under W",
        "probability <= 0.6 [ eventually holds(c.late) ]",
    ));
    let (record, mut _record_output_owner) = settle(&world, "Overtake");
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(
                IncompleteCause::RouteUnavailableRegionMdp
            ))
        ),
        "{record:#?}"
    );
    assert_eq!(record.region_cause, Some(RegionCause::MixedDelays));
    assert!(record.exact_probabilistic.is_none());
    assert!(record.probabilistic_counterexample.is_none());
    // Admission still requires regions; this source objective is not built.
    assert!(matches!(
        checker(&world, "Overtake"),
        Ok(TimedProbabilityRoute::Region)
    ));
}

#[trace("FR-204-AC-60", "FR-203-AC-37", "FR-125-AC-13", "FR-281-AC-11")]
#[test]
fn unbounded_mixed_stop_keeps_original_instancing_and_cancel_precedence() {
    let mut world = overtake(&unbounded(
        "Overtake",
        "under W",
        "probability <= 0.6 [ eventually holds(c.late) ]",
    ));
    fn run<'a>(
        world: &'a World,
        simulation: fsl_eval::simulation::model::ModelSimulationRequest<'a>,
        cancel: &Cancel,
    ) -> AnalyzeRecord {
        let analysis_request = ProductRequest {
            subject: ModelSubject {
                simulation,
                proof_bounds: Vec::new(),
            },
            claim: crate::claims::claim_ref(world.package.checker_record(), "Overtake"),
            limits: ExactProbLimits::default(),
        };
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().expect("engines"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request,
                output_limits.value,
            )],
            cancel,
            &crate::route::TestRoot::with_cancel(cancel).exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0)
    }
    let mut empty_initial = world.request();
    empty_initial.initial.clear();
    let record = run(&world, empty_initial, &Cancel::new());
    assert!(matches!(
        record.terminal().expect("no initial record").value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInitialState)
    ));
    assert_eq!(record.region_cause, None);
    let mut missing_universe = world.request();
    missing_universe.initial.clear();
    missing_universe.universes.clear();
    let record = run(&world, missing_universe, &Cancel::new());
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement else {
        panic!("an original RequiresBound refusal: {record:#?}");
    };
    assert_eq!(
        disposed.kind,
        fsl_analyze::analyze::DispositionKind::Unsupported
    );
    let diagnostic = disposed
        .diagnostic
        .as_ref()
        .expect("the original extent diagnostic");
    assert_eq!(
        (diagnostic.code.code(), diagnostic.code.cause()),
        ("unsupported_projection", "unbounded-extent")
    );
    assert!(
        matches!(&diagnostic.payload, fsl_analyze::analyze::Payload::Unbounded {
        kind, candidate, modes, ..
    } if capability_wire(*kind) == "probabilistic-satisfaction" && candidate.as_str() == "en-5"
        && modes.len() == 1 && modes[0].to_wire() == "unbounded"),
        "{diagnostic:?}"
    );
    assert_eq!(record.region_cause, None);
    let fixture = FixtureContext::new().with_deadline();
    let record = run(&world, world.request(), fixture.bounds().cancel());
    assert!(matches!(
        record.terminal().expect("cancellation record").value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
    assert_eq!(record.region_cause, None);
    // Keep a real initial snapshot but remove every instance of Call.
    for bytes in world.documents.snapshots.values_mut() {
        let mut snapshot: Value = serde_json::from_slice(bytes).expect("snapshot");
        snapshot["populations"][0]["objects"] = json!([]);
        *bytes = serde_json::to_vec(&snapshot).expect("snapshot bytes");
    }
    let mut simulation = world.request();
    simulation.universes[0].keys.clear();
    let record = run(&world, simulation, &Cancel::new());
    assert!(matches!(
        record.terminal().expect("no instance record").value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInstance)
    ));
    assert_eq!(record.region_cause, None);
    assert!(record.exact_probabilistic.is_none() && record.probabilistic_counterexample.is_none());
}

#[trace("FSpec-TC-374", "FSpec-FR-421-AC-12")]
#[trace("FSpec-FR-331-AC-74")]
#[test]
fn pinch_expected_elapsed_under_a_time_lock_is_not_read_at_integer_times() {
    let world = pinch(&every(
        "Pinch",
        "expected elapsed until holds(c.phase = 2) <= 2 ms",
    ));
    assert_region_not_built(&world, "Pinch", RegionCause::TimeLock);
}

#[trace("FSpec-TC-374", "FSpec-FR-421-AC-13")]
#[trace("FSpec-FR-331-AC-74")]
#[test]
fn fair_loop_is_not_read_at_integer_times() {
    let world = fair_loop(
        "probabilistic FairLoop using inf on M over (c: M::Call) under every scheduler \
         fair strong Call::leave on origin { probability >= 0.9 [ eventually holds(c.late) ] }\n",
    );
    assert_region_not_built(&world, "FairLoop", RegionCause::Fairness);
}

/// FR-203 "Initial states and instances": instancing is decided before the
/// claim's form is admitted, so over an empty `initial` list a claim whose
/// route is not built settles `no-initial-state` and never that stop.
#[trace("TC-3241", "FR-203-AC-37")]
#[test]
fn an_unbuilt_route_over_no_initial_state_settles_no_initial_state() {
    let world = fair_loop(
        "probabilistic FairLoop using inf on M over (c: M::Call) under every scheduler \
         fair strong Call::leave on origin { probability >= 0.9 [ eventually holds(c.late) ] }\n",
    );
    // The positive control: with an initial state the route is not built.
    assert_region_not_built(&world, "FairLoop", RegionCause::Fairness);
    let claim = crate::claims::claim_ref(world.package.checker_record(), "FairLoop");
    let mut simulation = world.request();
    simulation.initial.clear();
    let request = ProductRequest {
        subject: ModelSubject {
            simulation,
            proof_bounds: Vec::new(),
        },
        claim,
        limits: ExactProbLimits::default(),
    };
    let analysis_request = request;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item =
        exact_probabilistic_item(RequestIndex::new(0), analysis_request, output_limits.value);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &Engines::fsl().expect("the linked engines are admitted"),
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Inconclusive(
                fsl_replay::InconclusiveCause::NoInitialState
            ))
        ),
        "{record:#?}"
    );
    assert_eq!(record.region_cause, None, "{record:#?}");
}

/// An untimed `Call` package (a `time` declaration needs a package of one
/// object type) with the object types `Other` and its subtype `Sub`, and the
/// populations `others` and `subs` of them.
fn two_type_world(claims: &str) -> World {
    let document = timed_world::document(&[], &[("leave", &["late"])]);
    let mut document: Value = serde_json::from_slice(&document).expect("the fixture is JSON");
    for (name, supertypes, population) in [
        ("Other", vec![], "others"),
        ("Sub", vec![timed_world::ident("Other")], "subs"),
    ] {
        let identity = timed_world::ident(name);
        document["types"]
            .as_array_mut()
            .expect("types")
            .push(timed_world::wire_type(
                &identity,
                "object_type",
                json!({"supertypes": supertypes, "fields": [], "operations": [],
                    "relationships": []}),
            ));
        let mut added = document["populations"][0].clone();
        added["identity"] = json!(timed_world::ident(population));
        added["displayName"] = json!(timed_world::ident(population));
        added["members"] = json!([identity]);
        document["populations"]
            .as_array_mut()
            .expect("populations")
            .push(added);
    }
    timed_world::world(
        &serde_json::to_vec(&document).expect("the fixture serializes"),
        PROFILES,
        &format!(
            "pre Leave using v on M::Call::leave {{ not self.late }}\n\
             post Left using v on M::Call::leave {{ self.late = true }}\n\
             {claims}"
        ),
    )
}

/// FR-125-AC-13 over a claim with both an `over` parameter and an `on each`
/// activation: a missing universe of either type is `RequiresBound`, before
/// the other type's `no-initial-state` or conflicting identity, and the
/// producer and the checker give the same outcome.
#[trace("TC-520", "FR-125-AC-13")]
#[trace("TC-3241", "FR-203-AC-37", "FR-201-AC-86")]
#[test]
fn a_missing_universe_of_either_claim_type_precedes_the_other_types_outcome() {
    let claim = |name: &str, over: &str, each: &str, read: &str| {
        format!(
            "probabilistic {name} using inf on M over ({over}) under every scheduler \
             fair strong Call::leave on each ({each}) \
             {{ probability >= 0.9 [ eventually holds({read}.late) ] }}\n"
        )
    };
    let mut world = two_type_world(&format!(
        "{}{}",
        claim("OverCall", "c: M::Call", "o: M::Other", "c"),
        claim("OverOther", "o: M::Other", "c: M::Call", "c"),
    ));
    let universe = |node: &str| PopulationUniverse {
        population: DeclarationKey {
            package: timed_world::PACKAGE.to_owned(),
            node: timed_world::ident(node),
        },
        keys: vec!["k".to_owned()],
    };
    // `k` is an `Other` in `others` and a `Sub` in `subs`.
    for bytes in world.documents.snapshots.values_mut() {
        let mut snapshot: Value = serde_json::from_slice(bytes).expect("the snapshot is JSON");
        for (population, name) in [("others", "Other"), ("subs", "Sub")] {
            snapshot["populations"]
                .as_array_mut()
                .expect("populations")
                .push(
                    json!({"population": timed_world::ident(population), "complete": true,
                    "objects": [{"key": "k", "type": timed_world::ident(name), "fields": {}}]}),
                );
        }
        *bytes = serde_json::to_vec(&snapshot).expect("the snapshot serializes");
    }
    // `OverCall`: `Call` has its universe and there is no initial state, and
    // `Other` has no universe. `OverOther`: `Other`'s records conflict, and
    // `Call` has no universe.
    for (name, initial, universes) in [
        ("OverCall", false, vec![universe("calls")]),
        (
            "OverOther",
            true,
            vec![universe("others"), universe("subs")],
        ),
    ] {
        let claim = crate::claims::claim_ref(world.package.checker_record(), name);
        let mut simulation = world.request();
        let mut input = world.subject_input();
        simulation.universes = universes.clone();
        input.universes = universes;
        if !initial {
            simulation.initial.clear();
            input.initial.clear();
        }
        let request = ProductRequest {
            subject: ModelSubject {
                simulation,
                proof_bounds: Vec::new(),
            },
            claim,
            limits: ExactProbLimits::default(),
        };
        let analysis_request = request;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let record = analyze_items(
            &Engines::fsl().expect("the linked engines are admitted"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request,
                output_limits.value,
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0);
        // `RequiresBound` settles `unsupported`, `unbounded-extent`.
        assert!(record.terminal().is_none(), "{name}: {record:#?}");
        assert!(
            format!("{record:?}").contains("unbounded-extent"),
            "{name}: {record:#?}"
        );

        let checker = fsl_replay::ProbabilityCheckSubject::from_checked(
            &world.package,
            input,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let item = claim_identity(claim).expect("the claim's identity");
        let cancel = Cancel::new();
        let bounds = fsl_replay_certificate_check::probability_certificate::ProbabilityBounds::new(
            &ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default()),
            &cancel,
        );
        let work =
            fsl_replay_certificate_check::probability_certificate::ProbabilityCheck::start(&bounds);
        assert!(
            matches!(
                checker.check_exact_reachability(
                    world.package.checked().probabilistic_model().claims(),
                    &item,
                    &ExactProbabilityCertificate { values: Vec::new() },
                    fsl_replay_certificate_check::probability_certificate::ExactGraphLimits {
                        max_states: 64,
                        max_edges: 64
                    },
                    &cancel,
                    &work,
                ),
                Err(ExactProbabilityGraphError::RequiresBound)
            ),
            "{name}"
        );
    }
}

/// FR-203-AC-37 over an `on each` claim that also has `over`, on the
/// unbuilt-route path: over an empty `initial` list it settles
/// `no-initial-state`, and with the universe missing too `RequiresBound`
/// (FR-125-AC-13), never the route's stop.
#[trace("TC-3241", "FR-203-AC-37", "FR-125-AC-13")]
#[test]
fn an_unbuilt_on_each_route_settles_its_instancing_outcome_first() {
    let world = fair_loop(
        "probabilistic Each using inf on M over (c: M::Call) under every scheduler \
         fair strong Call::leave on each (o: M::Call) \
         { probability >= 0.9 [ eventually holds(c.late) ] }\n",
    );
    // The positive control: with an initial state the route is not built.
    assert_region_not_built(&world, "Each", RegionCause::Fairness);
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Each");
    let settle = |bounded: bool| {
        let mut simulation = world.request();
        simulation.initial.clear();
        if !bounded {
            simulation.universes.clear();
        }
        let request = ProductRequest {
            subject: ModelSubject {
                simulation,
                proof_bounds: Vec::new(),
            },
            claim,
            limits: ExactProbLimits::default(),
        };
        let analysis_request = request;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().expect("the linked engines are admitted"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request,
                output_limits.value,
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0)
    };
    let record = settle(true);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Inconclusive(
                fsl_replay::InconclusiveCause::NoInitialState
            ))
        ),
        "{record:#?}"
    );
    let record = settle(false);
    assert!(record.terminal().is_none(), "{record:#?}");
    // `RequiresBound` settles `unsupported`, `unbounded-extent`.
    assert!(
        format!("{record:?}").contains("unbounded-extent"),
        "{record:#?}"
    );
}

/// The rows ADR-038 admits to digital clocks: a given-delay subject, and a
/// free-delay subject with no reachable time-lock.
#[trace("TC-2490", "FR-921-AC-5")]
#[test]
fn admitted_rows_are_digital_for_the_engine_and_the_checker() {
    let given = models::send_reply(
        3,
        None,
        &unbounded(
            "Given",
            "under Even",
            "probability >= 0.9 [ eventually holds(c.phase = 1) ]",
        ),
    );
    assert_digital(&given, "Given");
    let free = models::retx(
        &(unbounded(
            "Reach",
            "under every scheduler",
            "probability >= 0.9 [ eventually holds(c.late) ]",
        ) + &every("Mean", "expected elapsed until holds(c.late) <= 3 ms")
            + &every(
                "Deadline",
                "probability >= 0.99 [ eventually[0 ms, 4 ms] holds(c.late) ]",
            )),
    );
    assert_digital(&free, "Reach");
    assert_digital_proof(&free, "Mean");
    assert_digital_proof(&free, "Deadline");
}

/// EN-5 builds the claim on the region process, and the checker gives the
/// region route: the table's cause is built (QSL-3495 6.4).
fn assert_region(world: &World, claim: &str) {
    let (record, mut _record_output_owner) = settle(world, claim);
    assert_eq!(record.region_cause, None, "{claim}: {record:#?}");
    let found = checker(world, claim);
    assert!(
        matches!(found, Ok(TimedProbabilityRoute::Region)),
        "{claim}: {found:?}"
    );
}

/// A reachable time-lock admits digital clocks only for the maximum of a
/// reach or deadline-on-origin event: on `Split` the maximum of reaching
/// phase 2 is 1/2 on dense and integer times alike, the minimum 0 against 1/2.
/// The minimum reads the region process, on both sides.
#[trace("TC-2490", "FR-921-AC-5")]
#[trace("FSpec-TC-374", "FSpec-FR-421-AC-8")]
#[trace("FSpec-FR-331-AC-74")]
#[test]
fn a_time_lock_admits_digital_clocks_for_the_maximum_only() {
    let form = "eventually[0 ms, 3 ms] holds(c.phase = 2)";
    let world = models::split(
        &(every("Most", &format!("probability <= 0.6 [ {form} ]"))
            + &every("Least", &format!("probability >= 0.25 [ {form} ]"))),
    );
    assert_digital_proof(&world, "Most");
    assert_region(&world, "Least");
}

/// A free-delay subject read from a later position takes the region process
/// for an elapsed quantile (FR-877-AC-7, ADR-038 argument L), and the claim is
/// decided there. On `Skew` the measure is `2 - t` after `lost` and `1 + t`
/// after kept, so `Pr(M <= 1 ms)` has minimum 0 (any `t` in (0, 1)); `quantile
/// 0.4 <= 1 ms` needs that probability at least 0.4 on every scheduler, so it
/// is refuted with the region process's counterexample. The result exposes no
/// shifted minimum, so FR-877-AC-8 stays traced on `row_3445_elapsed_quantile_routes`.
#[trace("TC-2490", "FR-921-AC-5")]
#[test]
fn a_free_subject_read_from_a_later_position_is_decided_on_regions() {
    let world = models::skew(&every(
        "Later",
        "quantile 0.4 of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) <= 1 ms",
    ));
    let (record, mut _record_output_owner) = settle(&world, "Later");
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Refuted)
        ),
        "Later: {record:#?}"
    );
    assert_eq!(record.region_cause, None, "Later");
    assert!(record.probabilistic_counterexample.is_some(), "Later");
    let found = checker(&world, "Later");
    assert!(
        matches!(found, Ok(TimedProbabilityRoute::Region)),
        "Later: {found:?}"
    );
}

#[trace("TC-2490", "FR-921-AC-5")]
#[trace("FSpec-FR-331-AC-74")]
#[trace("FR-204-AC-58")]
#[test]
fn a_nested_window_over_free_delays_needs_regions() {
    let world = models::skew(&every(
        "Nested",
        "probability >= 0.4 [ eventually[0 ms, 4 ms] \
         (holds(c.inflight and not c.late) and eventually[0 ms, 1 ms] holds(c.late)) ]",
    ));
    assert_region(&world, "Nested");
    // A nested window proper is read by FR-196's window monitor over the
    // region process, on both sides. By hand: `late` is set by `left` at 2 ms
    // (lost) or by `right` at `t + 2` in [2, 3] ms (kept), each a position
    // whose same-instant successors keep `late`, so `always[0, 0] late` holds
    // there and the value is 1 on every behaviour.
    let dual = models::skew(&every(
        "Dual",
        "probability >= 0.4 [ eventually[0 ms, 4 ms] always[0 ms, 0 ms] holds(c.late) ]",
    ));
    assert_region(&dual, "Dual");
    let (record, mut _record_output_owner) = settle(&dual, "Dual");
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::ExactValue { value, .. },
                ..
            }) if value.value() == &ratio(1, 1)
        ),
        "Dual: {record:#?}"
    );
}

/// The claim is decided on the region process, on both sides, and proved with
/// the exact value `value` (the bound is read at that extremum).
fn assert_region_proved(world: &World, claim: &str, value: Rational) {
    assert_region(world, claim);
    let (record, mut _record_output_owner) = settle(world, claim);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::ExactValue { value: found, .. },
                ..
            }) if found.value() == &value
        ),
        "{claim}: {record:#?}"
    );
}

/// The claim is decided on the region process and refuted.
fn assert_region_refuted(world: &World, claim: &str) {
    assert_region(world, claim);
    let (record, mut _record_output_owner) = settle(world, claim);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Refuted)
        ),
        "{claim}: {record:#?}"
    );
}

/// A Boolean combination of windows is read by the same window monitor as a
/// nested window, over the region process on both sides (QSL-3693), and so is
/// a window over a combination (QSL-3857, FR-204-AC-58). On `Skew` (free
/// delays) `late` is set by `left` at 2 ms (lost) or by `right` at `t + 2`
/// (kept, `t` the time of `first`, in [0, 1]); both windows below hold at
/// every position that reads `late` within their span.
///
/// The `Nested` conjunct, `eventually[0, 4 ms] (inflight and eventually[0, 1 ms]
/// late)`, holds on every behaviour: lost, `left` at 2 ms is a position with
/// `inflight` and `late`; kept, `right` at `t + 2` <= 3 ms is one. The
/// first conjunct `eventually[0, 4 ms] late` holds too (`late` is set by
/// 3 ms), so the `and` has value 1 under every scheduler.
#[trace("TC-2490", "FR-921-AC-5")]
#[trace("FR-204-AC-58")]
#[test]
fn a_combination_of_windows_needs_regions_and_a_window_over_a_combination_is_decided() {
    let world = models::skew(&every(
        "Both",
        "probability >= 0.4 [ eventually[0 ms, 4 ms] holds(c.late) and eventually[1 ms, 4 ms] holds(c.late) ]",
    ));
    assert_region(&world, "Both");
    let either = models::skew(&every(
        "Either",
        "probability >= 0.4 [ eventually[0 ms, 4 ms] holds(c.late) or holds(c.inflight) ]",
    ));
    assert_region(&either, "Either");
    let nested = models::skew(&every(
        "Nested",
        "probability >= 0.4 [ eventually[0 ms, 4 ms] holds(c.late) and \
         eventually[0 ms, 4 ms] (holds(c.inflight) and eventually[0 ms, 1 ms] holds(c.late)) ]",
    ));
    assert_region_proved(&nested, "Nested", ratio(1, 1));
}

/// `eventually[0, 4 ms] (inflight and not late and eventually[0, 1 ms] late)`
/// on `Skew`, over every scheduler. By hand, positions are the initial state
/// (time 0), each step's post-state, and the idle tail after `late`; a delay
/// is no position. `first` fires at `t` in [0, 1] (the scheduler picks `t`
/// before the fair coin).
/// * lost (1/2): `inflight` holds from `first` at `t`; `left` fires at 2 ms
///   (`y <= 2` forces it, `y >= 2` enables it) setting `late`. The position
///   at `t` has `inflight and not late` and needs `late` within [t, t + 1],
///   so `2 <= t + 1`: `t = 1`. At `left` itself `late` holds. Value 1 iff
///   `t = 1`, else 0.
/// * kept (1/2): `start` fires at 1 ms (`y <= 1` forces it, `y >= 1` enables
///   it) setting `inflight`; that position has `not late` and needs `late`
///   within [1, 2]; `right` fires at `t + 2`, so `t = 0`. Value 1 iff
///   `t = 0`, else 0.
///
/// So `t = 0` gives 1/2, `t = 1` gives 1/2, `t` in (0, 1) gives 0: minimum 0
/// and maximum 1/2.
#[trace("TC-2490", "FR-921-AC-5")]
#[trace("FSpec-FR-331-AC-74")]
#[trace("FR-204-AC-58")]
#[test]
fn a_window_over_a_combination_takes_the_region_route_and_is_decided() {
    let form = "eventually[0 ms, 4 ms] \
         (holds(c.inflight and not c.late) and eventually[0 ms, 1 ms] holds(c.late))";
    let least = models::skew(&every("Least", &format!("probability >= 0.4 [ {form} ]")));
    assert_region_refuted(&least, "Least");
    let most = models::skew(&every("Most", &format!("probability <= 0.6 [ {form} ]")));
    assert_region_proved(&most, "Most", ratio(1, 2));
}

/// `not (eventually[0, 2 ms] late)` on `Skew`: `late` is set at 2 ms when
/// lost, so the window holds; kept, `right` sets it at `t + 2`, inside the
/// window only when `t = 0`. The window has value 1 at `t = 0` and 1/2
/// otherwise, so its `not` has value 0 at `t = 0` and 1/2 otherwise:
/// minimum 0, maximum 1/2.
#[trace("TC-2490", "FR-921-AC-5")]
#[trace("FR-204-AC-58")]
#[test]
fn a_negated_window_takes_the_region_route_and_is_decided() {
    let form = "not (eventually[0 ms, 2 ms] holds(c.late))";
    let least = models::skew(&every("Least", &format!("probability >= 0.4 [ {form} ]")));
    assert_region_refuted(&least, "Least");
    let most = models::skew(&every("Most", &format!("probability <= 0.6 [ {form} ]")));
    assert_region_proved(&most, "Most", ratio(1, 2));
}

/// `eventually[0, 1 ms] (inflight and phase = 1) implies eventually[0, 1 ms]
/// late` on `Skew`. The antecedent holds when lost (`first` at `t <= 1`
/// leaves phase 1 with `inflight`) and fails when kept (`inflight` is
/// set only by `start` at 1 ms, into phase 2). Lost, `late` is set at 2 ms,
/// outside [0, 1]: the consequent fails and the implication is 0. Kept, the
/// antecedent fails: the implication is 1. Value 1/2 under every scheduler.
#[trace("TC-2490", "FR-921-AC-5")]
#[trace("FR-204-AC-58")]
#[test]
fn an_implication_between_windows_takes_the_region_route_and_is_decided() {
    let form = "eventually[0 ms, 1 ms] holds(c.inflight and c.phase = 1) implies \
         eventually[0 ms, 1 ms] holds(c.late)";
    let least = models::skew(&every("Least", &format!("probability >= 0.4 [ {form} ]")));
    assert_region_proved(&least, "Least", ratio(1, 2));
    let most = models::skew(&every("Most", &format!("probability <= 0.6 [ {form} ]")));
    assert_region_proved(&most, "Most", ratio(1, 2));
}

#[trace("TC-2490", "FR-921-AC-5")]
#[trace("FSpec-FR-331-AC-74")]
#[test]
fn an_unweighted_time_fraction_needs_regions() {
    let world = models::send_reply(
        0,
        None,
        &under(
            "Even",
            "Burst",
            "mean of (fraction holds(c.phase = 1) over [0, 1 ms]) <= 0.7",
        ),
    );
    assert_region_not_built(&world, "Burst", RegionCause::UnweightedTimeFraction);
}

/// TC-374's `Skew` reading: a delay-weighted fraction over free delays.
#[trace("TC-2490", "FR-921-AC-5")]
#[trace("FSpec-TC-374", "FSpec-FR-421-AC-11")]
#[trace("FSpec-FR-331-AC-74")]
#[test]
fn a_delay_weighted_fraction_over_free_delays_needs_regions() {
    let world = models::skew(&every(
        "Weighted",
        "probability <= 0.6 [ fraction holds(c.inflight and not c.late) over [0, 2 ms] weighted by delay >= rational(1, 4) ]",
    ));
    assert_region_not_built(&world, "Weighted", RegionCause::DelayWeightedFraction);
}

/// A strict subject takes the region route on both sides.
#[trace("TC-2490", "FR-921-AC-5")]
#[test]
fn a_strict_subject_takes_the_region_route() {
    let world = models::two_clocks(
        true,
        &every(
            "Strict",
            "probability <= 0.5 [ eventually[0 ms, 4 ms] holds(c.late) ]",
        ),
    );
    let (record, mut _record_output_owner) = settle(&world, "Strict");
    assert_eq!(record.region_cause, None);
    let found = checker(&world, "Strict");
    assert!(
        matches!(found, Ok(TimedProbabilityRoute::Region)),
        "{found:?}"
    );
}

/// One window not opening at zero is `ClaimForm::SingleWindow`: no digital
/// row admits it. Over free delays the region process builds it and the
/// checker reads the same route from its own formula shape. Given delays also
/// take that route: the sole send at 3 ms makes the event in [1, 4] true with
/// probability 1, refuting the bound 1/2.
#[trace("FR-921-AC-5", "FR-204-AC-47")]
#[test]
fn a_single_window_not_opening_at_zero_takes_the_region_route_over_free_and_given_delays() {
    let free = models::two_clocks(
        false,
        &every(
            "Window",
            "probability <= 0.5 [ eventually[1 ms, 4 ms] holds(c.late) ]",
        ),
    );
    assert_region(&free, "Window");
    let given = models::send_reply(
        3,
        None,
        &every(
            "Window",
            "probability <= 0.5 [ eventually[1 ms, 4 ms] holds(c.phase = 1) ]",
        ),
    );
    assert_region(&given, "Window");
    assert!(matches!(
        super::routes::exact(&given, "Window").verdict,
        super::routes::Verdict::Refuted(None)
    ));
}

/// The three event shapes over one window `[1 ms, 4 ms]` not opening at zero
/// (`eventually`, `always`, `until`) are each `ClaimForm::SingleWindow`: over
/// the closed, free-delay `Skew` no digital row admits them and the table's
/// `SingleWindow` cause is built (FR-421 table, `region_built`: free and no
/// workload), so EN-5 builds them on the region process and the checker reads
/// the same route from its own formula shape.
#[trace("FSpec-FR-421-AC-8", "FR-921-AC-5")]
#[test]
fn each_event_window_shape_not_opening_at_zero_takes_the_region_route_over_free_delays() {
    for (name, event) in [
        ("Eventually", "eventually[1 ms, 4 ms] holds(c.late)"),
        ("Always", "always[1 ms, 4 ms] holds(c.inflight)"),
        ("Until", "holds(c.inflight) until[1 ms, 4 ms] holds(c.late)"),
    ] {
        let world = models::skew(&every(name, &format!("probability <= 0.5 [ {event} ]")));
        assert_region(&world, name);
    }
}

/// A strict subject keeps the grid walk for a window not opening at zero
/// under a given delay too: strictness is the claim's second cause
/// (`STRICT_GRID_WALK`), so the table reads `Region(Strict)`, which is built,
/// where the same window over a closed given-delay subject names
/// `SingleWindow` and builds nothing.
#[trace("FSpec-FR-421-AC-10", "FR-922-AC-4")]
#[test]
fn a_strict_single_window_keeps_the_grid_walk() {
    let strict_given = model(
        &["x"],
        &[("send", &["phase"])],
        &(String::from(
            "pre Send using v on M::Call::send { self.phase = 0 and self.x > 0 ms }\n\
             post Sent using v on M::Call::send { self.phase = 1 }\n\
             delay M::Call::send ~ discrete { 3 ms: 1 };\n",
        ) + &every(
            "Window",
            "probability <= 0.5 [ eventually[1 ms, 4 ms] holds(c.phase = 1) ]",
        )),
    );
    let (record, mut _record_output_owner) = settle(&strict_given, "Window");
    assert_eq!(record.region_cause, None, "{record:#?}");
    let found = checker(&strict_given, "Window");
    assert!(
        matches!(found, Ok(TimedProbabilityRoute::Region)),
        "{found:?}"
    );
}
