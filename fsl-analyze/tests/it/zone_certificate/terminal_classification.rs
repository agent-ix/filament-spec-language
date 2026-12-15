// SPDX-License-Identifier: AGPL-3.0-or-later
//! Terminal predicate truth, undefinedness and unknown readings stay distinct
//! in the independently implemented timed producer and certificate checker.

use super::*;
use filament_exact::LimitKind;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::zone_check::{check_timed_model, ZoneCheckItem, ZoneCheckRequest, ZoneUndecided};
use fsl_eval::simulation::model::{
    ModelSimulationRequest, ModelSystem, TerminalClass, TimedStop, TimedSubjectRefusal,
};
use fsl_eval::simulation::{ExpansionLimit, TransitionSystem};
use fsl_replay::{CertifiedItem, CounterexampleKind, UndefinedLocus};
use serde_json::json;

const SAFE_CLAIM: &str = "temporal Safe using inf over (c: M::Call) clock \"model-steps\" on origin { always holds(true) }\n";

fn terminal_world(terminals: &str, phases: &[i64], bound: &str) -> World {
    let mut world = crate::timed_world::world_armed_with_mode(
        &document(&[], &[]),
        INFINITE,
        &format!("model N = \"test/timed\";\n{DENSE}{bound}{terminals}{SAFE_CLAIM}"),
        &["a", "b"],
        &[],
        CheckMode::Kernel,
    );
    let mut snapshot: serde_json::Value = serde_json::from_slice(
        world
            .documents
            .snapshots
            .values()
            .next()
            .expect("one snapshot"),
    )
    .expect("snapshot JSON");
    for (object, phase) in snapshot["populations"][0]["objects"]
        .as_array_mut()
        .expect("objects")
        .iter_mut()
        .zip(phases)
    {
        object["fields"]["phase"] = json!({"integer": phase.to_string()});
    }
    world.documents.snapshots.clear();
    world
        .documents
        .snapshots
        .insert(world.initial[0].clone(), snapshot.to_string().into_bytes());
    world
}

fn run(simulation: ModelSimulationRequest<'_>) -> Outcome {
    run_derived(
        simulation,
        ZoneCheckItem::DeadlockFreedom,
        ObligationKind::DeadlockFreedom,
    )
}

fn run_derived(
    simulation: ModelSimulationRequest<'_>,
    item: ZoneCheckItem<'_>,
    kind: ObligationKind,
) -> Outcome {
    let model = simulation
        .input
        .timed_models
        .first()
        .expect("one timed model")
        .model();
    let system = ModelSystem::new(simulation).expect("the native subject admits");
    let timed = TimedSystem::new(&system, model).expect("dense time");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item,
            obligation: ItemObligation {
                subject: serde_json::Value::String(SUBJECT.to_owned()),
                kind,
                reductions: Default::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Default::default(),
        },
        &Cancel::new(),
    )
    .expect("the timed item runs")
}

fn check_over(
    world: &World,
    simulation: ModelSimulationRequest<'_>,
    certificate: &Certificate,
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<ItemObligation<serde_json::Value>>> {
    let expected = ItemObligation {
        subject: serde_json::Value::String(SUBJECT.to_owned()),
        kind: ObligationKind::DeadlockFreedom,
        reductions: Default::default(),
    };
    let model = simulation
        .input
        .timed_models
        .first()
        .expect("one timed model")
        .model();
    check_derived(
        world,
        &simulation,
        model,
        CertifiedItem::DeadlockFreedom,
        &expected,
        certificate,
    )
}

fn check_derived(
    world: &World,
    simulation: &ModelSimulationRequest<'_>,
    model: &str,
    item: CertifiedItem<'static>,
    expected: &ItemObligation<serde_json::Value>,
    certificate: &Certificate,
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<ItemObligation<serde_json::Value>>> {
    let provision = simulation
        .source_package()
        .map(|_| crate::timed_world::package_provision(&world.package, simulation.limits.emit));
    fsl_replay::check_zone_certificate(
        fsl_replay::ZoneCertificateRequest {
            identity: world.system().identity_limits(),
            subject: fsl_replay::checked_subject(simulation, Vec::new()).expect("original subject"),
            package_provision: Ok(provision),
            model,
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            item,
        },
        expected,
        &fsl_replay::read_stored_certificate(certificate).expect("matrix"),
        CertificateCheckLimits::default(),
        &Cancel::new(),
    )
}

fn with_routes(world: &World, inspect: impl Fn(ModelSimulationRequest<'_>)) {
    let source = world.request();
    assert!(source.source_package().is_some());
    inspect(source);
    let declarations = crate::shared_world::declarations(
        std::str::from_utf8(&world.extra.unit).expect("fixture source"),
        &crate::shared_world::UnitSource {
            authority: "test",
            identity: "fr-239",
            path: "fr-239.native",
        },
        "package",
        &world.documents.packages,
        crate::shared_world::OperationClauses::Parsed,
        Vec::new(),
    )
    .expect("the original source assembles for strict emission");
    let mut owner =
        fsl_package::UseEmissionBudget::new(fsl_package::EmitLimits::fixture(), &Cancel::new());
    let graph = owner
        .check_source(
            declarations,
            CheckMode::Kernel,
            Default::default(),
            &fsl_eval::value::S6aRewardEvaluator,
            false,
        )
        .expect("the terminal source checks without unwritten timed members");
    let package = fsl_package::link_prepared(graph, owner).expect("original source owner");
    let emission = fsl_package::emit(
        &package,
        &fsl_package::EmitRequest::original(fsl_package::EmitLimits::fixture()),
    )
    .expect("the terminal fixture emits");
    let limits = fsl_package::V2ReadLimits::fixture();
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &world.documents.packages,
        limits,
    )
    .expect("strict package admission");
    let mut budget = limits.native_join_budget();
    let identities =
        fsl_package::identity_rows(&emission, &admitted, &mut budget).expect("identity witnesses");
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut budget)
        .expect("equality witnesses");
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .expect("the original witnesses join");
    let input = fsl_eval::simulation::model::PackageModelInput::of(
        &bare,
        &world.documents.packages,
        Default::default(),
    )
    .expect("package-native model input");
    let mut simulation = world.request();
    simulation.input = input.input();
    assert!(simulation.source_package().is_none());
    inspect(simulation);
}

fn settled(world: &World, outcome: &Outcome) -> fsl_replay::settle::zone_check::ZoneCheckRecord {
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut owner = crate::analyze_cli_support::output_admission_for_limits(&limits);
    settle_zone_check(
        ZoneItem::Outcome(outcome),
        crate::zone_replay::settlement_request(
            world,
            fsl_replay::CertifiedItem::DeadlockFreedom,
            CertificateCheckLimits::default(),
            Default::default(),
            &Cancel::new(),
        ),
        &mut owner,
    )
    .expect("the native settlement retains its evidence")
}

/// The requested kind, expected obligation and evidence are independent inputs.
#[trace("FR-245-AC-19")]
#[test]
fn both_routes_verify_derived_identities_and_time_lock_divergence() {
    let world = terminal_world("terminal Done using v on M when { true };\n", &[0, 0], "");
    with_routes(&world, |simulation| {
        let model = simulation
            .input
            .timed_models
            .first()
            .expect("one timed model")
            .model();
        let deadlock = proved(run(simulation.clone()));
        let mut time_lock = proved(run_derived(
            simulation.clone(),
            ZoneCheckItem::TimeLockFreedom,
            ObligationKind::TimeLockFreedom,
        ));
        let expected_deadlock = ItemObligation {
            subject: serde_json::Value::String(SUBJECT.to_owned()),
            kind: ObligationKind::DeadlockFreedom,
            reductions: Default::default(),
        };
        let expected_time_lock = ItemObligation {
            subject: serde_json::Value::String(SUBJECT.to_owned()),
            kind: ObligationKind::TimeLockFreedom,
            reductions: Default::default(),
        };
        for (certificate, expected, item, swapped, identity, other) in [
            (
                &deadlock,
                &expected_deadlock,
                CertifiedItem::DeadlockFreedom,
                CertifiedItem::TimeLockFreedom,
                ItemIdentity::DeadlockFreedom,
                ItemIdentity::TimeLockFreedom,
            ),
            (
                &time_lock,
                &expected_time_lock,
                CertifiedItem::TimeLockFreedom,
                CertifiedItem::DeadlockFreedom,
                ItemIdentity::TimeLockFreedom,
                ItemIdentity::DeadlockFreedom,
            ),
        ] {
            let check_item = |model: &str, request, obligation| {
                check_derived(&world, &simulation, model, request, obligation, certificate)
            };
            let honest = check_item(model, item.clone(), expected);
            assert!(
                matches!(honest, Ok(ZoneCertificateVerdict::Accepted)),
                "{honest:?}"
            );
            let mismatch = check_item(model, swapped, expected).expect_err("swapped derived kind");
            assert!(
                matches!(
                    &mismatch,
                    ZoneCertificateRefusal::IdentityMismatch { certificate, recompiled }
                        if **certificate == identity && **recompiled == other
                ),
                "{mismatch:?}"
            );
            let foreign = ItemObligation {
                subject: serde_json::Value::String("foreign".to_owned()),
                ..expected.clone()
            };
            let mismatch =
                check_item(model, item.clone(), &foreign).expect_err("foreign obligation");
            assert!(
                matches!(
                    &mismatch,
                    ZoneCertificateRefusal::ObligationMismatch { certificate, item }
                        if certificate.as_ref() == expected && item.as_ref() == &foreign
                ),
                "{mismatch:?}"
            );
            let wrong_model =
                check_item("Missing", item, expected).expect_err("absent timed model");
            assert!(
                matches!(
                    &wrong_model,
                    ZoneCertificateRefusal::TimedSubject(reason)
                        if matches!(reason.as_ref(), TimedSubjectRefusal::NoTimedModel { model } if model == "Missing")
                ),
                "{wrong_model:?}"
            );
        }
        // A terminal target requires a tick source. Keep the dense witness's
        // path and target index intact so only the semantic check can fail.
        let reporting = time_lock.initials[0];
        let witness = &mut time_lock.divergence.as_mut().expect("node witnesses")[reporting];
        let DivergentTarget::Quiescent(target) = witness.target else {
            panic!("the dense initial node reaches a quiescent target");
        };
        witness.target = DivergentTarget::Terminal(target);
        let invalid = check_derived(
            &world,
            &simulation,
            model,
            CertifiedItem::TimeLockFreedom,
            &expected_time_lock,
            &time_lock,
        )
        .expect("the witness still has a valid shape");
        assert_verdict(
            &invalid,
            &rejected(CertificateRule::WitnessFails, node(reporting)),
        );

        assert!(!time_lock
            .divergence
            .take()
            .expect("node witnesses")
            .is_empty());
        let malformed = check_derived(
            &world,
            &simulation,
            model,
            CertifiedItem::TimeLockFreedom,
            &expected_time_lock,
            &time_lock,
        )
        .expect("the model and obligation still agree");
        assert_verdict(
            &malformed,
            &rejected(
                CertificateRule::Malformed,
                CertificateLocus::CertificateMember(CertificateMember::Divergence),
            ),
        );
    });
}

/// FR-124-AC-10's two-object terminal predicate: false outweighs undefined,
/// otherwise undefined refutes, and all true intends the state.
#[test]
#[trace("FR-124-AC-10", "FR-239-AC-17", "FR-245-AC-17")]
fn an_undefined_terminal_is_not_a_timed_deadlock_freedom_proof() {
    let terminal =
        "terminal Done using v on M when { remainder(2 - self.phase) = 1 or self.phase = 3 };\n";
    let declarations =
        format!("function remainder using v(x: Integer): Integer pure {{ 3 mod x }}\n{terminal}");
    for (phases, undefined, holds) in [
        ([2, 1], false, false),
        ([2, 3], true, false),
        ([0, 3], false, true),
    ] {
        let world = terminal_world(&declarations, &phases, "");
        with_routes(&world, |simulation| {
            let outcome = run(simulation.clone());
            if holds {
                let certificate = proved(outcome);
                let checked = check_over(&world, simulation, &certificate);
                assert!(
                    matches!(checked, Ok(ZoneCertificateVerdict::Accepted)),
                    "{checked:?}"
                );
            } else {
                assert!(matches!(
                    settled(&world, &outcome).value(),
                    TerminalValue::Refuted
                ));
                let ZoneCheckOutcome::Violated { counterexample, .. } = outcome else {
                    panic!("terminal failure must refute: {outcome:?}")
                };
                match (&counterexample.kind, undefined) {
                    (CounterexampleKind::Deadlock, false) => {}
                    (CounterexampleKind::UndefinedEvaluation(reading), true) => {
                        assert_eq!(reading.site.position, 0);
                        assert!(
                            matches!(&reading.site.locus, UndefinedLocus::Terminal(model) if model.identity() == "test/timed")
                        );
                    }
                    _ => panic!(
                        "the terminal class retains its distinct evidence: {counterexample:?}"
                    ),
                }
                let control =
                    terminal_world("terminal Done using v on M when { true };\n", &phases, "");
                let certificate = proved(run(control.request()));
                let checked = check_over(&world, simulation, &certificate);
                assert!(
                    matches!(
                        checked,
                        Ok(ZoneCertificateVerdict::Rejected(CertificateRejection {
                            rule: CertificateRule::BadState,
                            ..
                        }))
                    ),
                    "{checked:?}"
                );
            }
        });
    }
}

/// FR-124-AC-11: one unknown declaration and no true sibling cannot prove;
/// a true sibling still intends the state.
#[test]
#[trace("FR-124-AC-11", "FR-239-AC-17", "FR-245-AC-17", "FR-235-AC-10")]
fn an_unknown_terminal_never_supplies_a_timed_certificate_pass() {
    let bound = "bound OnePerSet on M::calls [1]\n";
    for sibling in ["false", "true"] {
        let terminal = format!("terminal Done using v on M when {{ exists(p in M::calls : true) }};\nterminal Stop using v on N when {{ {sibling} }};\n");
        let world = terminal_world(&terminal, &[0, 0], bound);
        with_routes(&world, |simulation| {
            let system = ModelSystem::new(simulation.clone()).expect("the subject admits");
            let state = system.try_initial().expect("initial domain").remove(0);
            if sibling == "true" {
                assert!(matches!(
                    system.terminal_class(&state, false),
                    Ok(TerminalClass::Intended)
                ));
                let certificate = proved(run(simulation.clone()));
                let checked = check_over(&world, simulation, &certificate);
                assert!(
                    matches!(checked, Ok(ZoneCertificateVerdict::Accepted)),
                    "{checked:?}"
                );
            } else {
                let Ok(TerminalClass::Undecided { model: expected }) =
                    system.terminal_class(&state, false)
                else {
                    panic!("the bounded population makes Done undecided")
                };
                let outcome = run(simulation.clone());
                let ZoneCheckOutcome::Undecided {
                    cause: ZoneUndecided::UndecidedSuccessor(TimedStop::Undecided(reading)),
                    ..
                } = &outcome
                else {
                    panic!("the terminal reading stays undecided: {outcome:?}")
                };
                assert!(matches!(
                    &reading.site,
                    fsl_eval::simulation::model::TimedSite::Terminal { model }
                        if model == expected.identity()
                ));
                let location = reading
                    .location
                    .as_ref()
                    .expect("the terminal declaration location");
                let resolved = simulation
                    .input
                    .terminal_at(location)
                    .expect("the original terminal rows resolve")
                    .expect("the location names a terminal declaration");
                assert_eq!(
                    resolved, expected,
                    "aliases share identity but not declaration ordinal"
                );
                let record = settled(&world, &outcome);
                assert!(matches!(
                    record.value(),
                    TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor)
                ));
                assert!(
                    record.limit_reached().is_none(),
                    "unknown is not a meter denial"
                );
                let control = terminal_world(
                    "terminal Done using v on M when { true };\n",
                    &[0, 0],
                    bound,
                );
                let certificate = proved(run(control.request()));
                let checked = check_over(&world, simulation, &certificate);
                assert!(
                    matches!(checked, Err(ZoneCertificateRefusal::Undecided)),
                    "{checked:?}"
                );
            }
        });
    }
}

/// A terminal predicate's actual evaluation meter stop keeps its native limit;
/// it is not evidence that the state is intended or deadlock-free.
#[test]
#[trace("FR-239-AC-17", "FR-245-AC-17", "FR-235-AC-10")]
fn a_terminal_evaluation_stop_is_preserved_by_both_timed_paths() {
    let world = terminal_world(
        "terminal Done using v on M when { self.phase + 1 > self.phase };\n",
        &[0, 0],
        "",
    );
    let certificate = proved(run(world.request()));
    with_routes(&world, |mut simulation| {
        simulation.limits.meter.work_units = 0;
        let outcome = run(simulation.clone());
        assert!(
            matches!(&outcome, ZoneCheckOutcome::Undecided { cause: ZoneUndecided::UndecidedSuccessor(TimedStop::Expansion(stop)), .. } if stop.limit == Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits)))
        );
        let record = settled(&world, &outcome);
        assert!(matches!(
            record.value(),
            TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor)
        ));
        assert_eq!(
            record.limit_reached(),
            Some(fsl_replay::ReachedLimit {
                limit: ModelCheckLimit::EvaluationMeter {
                    counter: LimitKind::WorkUnits
                },
                value: 0,
            })
        );
        let checked = check_over(&world, simulation, &certificate);
        assert!(
            matches!(&checked, Err(ZoneCertificateRefusal::NativeConstruction(stop)) if stop.limit == Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))),
            "{checked:?}"
        );
    });
}

/// A declaration intending a terminal state also governs the zone slice
/// after an upper-bounded operation guard can no longer enable a step.
#[test]
#[trace("FR-239-AC-17", "FR-245-AC-17")]
fn an_intended_terminal_is_safe_on_uncovered_clock_valuations() {
    let world = crate::timed_world::world(
        &document(&["x"], &[("go", &[])]),
        INFINITE,
        &format!(
            "{DENSE}pre Go using v on M::Call::go {{ self.x <= 1 ms }}\n\
            terminal Done using v on M when {{ true }};\n{SAFE_CLAIM}"
        ),
    );
    let mut certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    certificate.obligation.kind = ObligationKind::DeadlockFreedom;
    with_routes(&world, |simulation| {
        assert!(matches!(
            run(simulation.clone()),
            ZoneCheckOutcome::Holds { .. }
        ));
        let checked = check_over(&world, simulation, &certificate);
        assert!(
            matches!(checked, Ok(ZoneCertificateVerdict::Accepted)),
            "{checked:?}"
        );
    });
}

/// A syntactically nonempty enabled zone can miss every actual entry
/// valuation. Undefined terminal evidence must retain that entry slice.
#[test]
#[trace("FR-239-AC-17", "FR-245-AC-17", "FR-237-AC-18")]
fn an_undefined_terminal_retains_an_uncovered_entry_valuation() {
    let fixture = |predicate: &str| {
        crate::timed_world::world_armed_with_mode(
            &document(&["x"], &[("reach", &["phase", "x"]), ("go", &[])]),
            INFINITE,
            &format!(
                "{DENSE}\
                pre Reach using v on M::Call::reach {{ self.phase = 0 }}\n\
                post Reached using v on M::Call::reach {{ self.phase = 1 and self.x = 2 ms }}\n\
                pre Go using v on M::Call::go {{ self.phase = 1 and self.x <= 1 ms }}\n\
                function remainder using v(x: Integer): Integer pure {{ 3 mod x }}\n\
                terminal Done using v on M when {{ {predicate} }};\n{SAFE_CLAIM}"
            ),
            &["a"],
            &[],
            CheckMode::Kernel,
        )
    };
    let world = fixture("remainder(1 - self.phase) = 0");
    let control = fixture("true");
    let certificate = proved(run(control.request()));
    with_routes(&world, |simulation| {
        let package = simulation.source_package().is_none();
        let outcome = run(simulation.clone());
        let checked = check_over(&world, simulation, &certificate);
        let record = settled(&world, &outcome);
        // QSL-4471 cause 12: the package evaluator leaves this reached
        // terminal predicate undecided. Neither path may certify the control.
        if package {
            let ZoneCheckOutcome::Undecided {
                cause: ZoneUndecided::UndecidedSuccessor(TimedStop::Undecided(reading)),
                limit_reached: None,
                ..
            } = &outcome
            else {
                panic!("package terminal reading: {outcome:?}");
            };
            assert!(matches!(
                &reading.site,
                fsl_eval::simulation::model::TimedSite::Terminal { model } if model == "test/timed"
            ));
            assert!(matches!(
                record.value(),
                TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor)
            ));
            assert!(
                matches!(checked, Err(ZoneCertificateRefusal::Undecided)),
                "{checked:?}"
            );
            return;
        }
        assert!(
            matches!(record.value(), TerminalValue::Refuted),
            "source producer {outcome:?}, settlement {record:?}, checker {checked:?}"
        );
        let ZoneCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("the uncovered entry refutes: {outcome:?}")
        };
        assert!(matches!(
            &counterexample.kind,
            CounterexampleKind::UndefinedEvaluation(reading) if reading.site.position == 1
        ));
        let mut forged = counterexample.clone();
        let CounterexampleKind::UndefinedEvaluation(reading) = &mut forged.kind else {
            panic!("terminal undefined evidence")
        };
        reading.site.position = 0;
        let forged_outcome = ZoneCheckOutcome::Violated {
            counterexample: forged,
            non_zeno: None,
            stats: Default::default(),
        };
        assert!(!matches!(
            settled(&world, &forged_outcome).value(),
            TerminalValue::Refuted
        ));
        assert!(
            matches!(
                checked,
                Ok(ZoneCertificateVerdict::Rejected(CertificateRejection {
                    rule: CertificateRule::BadState,
                    ..
                }))
            ),
            "source checker {checked:?}"
        );
    });
}
