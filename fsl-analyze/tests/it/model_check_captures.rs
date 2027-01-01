// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-337-AC-11 to AC-14 (TC-1267 steps 5 to 7): the engine fixes a temporal
//! clause's captures at the activation, ends the run with
//! `UndefinedEvaluation` located at a capture it cannot evaluate, and decides
//! keyable capture reads with activation-specific monitor states. Every run reads the
//! clause through the production letters over FR-124-AC-1's `Counter`
//! subject.

use crate::route::TestRoot;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{ExpansionLimits, ModelSystem};
use fsl_eval::temporal::{CaptureReading, UndefinedCause};
use fsl_replay::{
    check_closure, CertificateRule, CounterexampleKind, DisagreementCause, ModelCheckItem,
    ModelCheckLimits, ModelCheckOutcome, ModelTraceObservation, ModelTraceSubject, ModelTraceValue,
    ReplayLimits, SmtEncodingLimits, TemporalCertificateCheck, TemporalCounterexample,
    UndefinedEvaluation, UndefinedLocus,
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::CONTRACT;
use crate::model_settle_support::{envelope_at, request};
use crate::model_world::{self, Clause, World, BOUNDED, INFINITE};

fn world(profile: &str, activation: &str, formula: &str) -> World {
    world_from(profile, activation, formula, 0)
}

fn world_from(profile: &str, activation: &str, formula: &str, start: i64) -> World {
    World::with_kernel_functions(
        model_world::counter(),
        CONTRACT,
        "function q using v(x: Integer): Integer pure { 6 mod x }\n",
        profile,
        &[Clause {
            activation,
            formula,
        }],
        &[("c", json!({"value": {"integer": start.to_string()}}))],
    )
}

fn each(guard: &str) -> String {
    format!("on each (q: M::Counter) when ({guard})")
}

/// The run of the world's one clause through its production letters.
fn run(world: &World, limits: ModelCheckLimits) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    run_over(world, limits, world.subject(&["c"]))
}

/// [`run`] over `subject`, the world's subject or a variant of it.
fn run_over(
    world: &World,
    limits: ModelCheckLimits,
    subject: fsl_eval::model_subject::ModelSubject<'_>,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    let system = ModelSystem::new(
        subject.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("the clause has letters");
    let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&world.package);
    let root = TestRoot::new();
    let mut exec = root.exec();
    check_model(
        ModelCheckRequest {
            native_execution_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &temporal_clock_selections,
            subject,
            item: ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut exec,
    )
}

fn prefix(world: &World, outcome: &ModelCheckOutcome) -> Vec<i64> {
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    world
        .positions(&["c"], counterexample)
        .iter()
        .map(|state| world.extra.domain.integer(state, "c", "value"))
        .collect()
}

fn holds(outcome: &ModelCheckOutcome) {
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "expected Holds, got {outcome:?}"
    );
}

const UNREAD: &str = "capture n: Int[0, 3] = c.value; ";

/// FR-337-AC-11: a capture no `holds` condition reads changes no verdict.
#[trace("TC-1267", "FR-337-AC-11")]
#[test]
fn an_unread_capture_returns_the_verdict_of_the_clause_without_it() {
    let formula = "eventually[0,1] holds(c.value = 3)";
    for (guard, violated) in [("c.value = 1", true), ("c.value >= 2", false)] {
        for captures in [UNREAD, ""] {
            let world = world(BOUNDED, &each(guard), &format!("{captures}{formula}"));
            let outcome = run(&world, ModelCheckLimits::default()).expect("checked");
            if violated {
                assert_eq!(prefix(&world, &outcome), [0, 1, 2], "{guard} {captures}");
            } else {
                holds(&outcome);
            }
        }
    }
}

/// FR-337-AC-11: the capture `z` has no value at the activation at value 2,
/// so the run ends `UndefinedEvaluation` located at `z`, at position 2.
#[trace("TC-1267", "FR-337-AC-11")]
#[test]
fn an_undefined_capture_is_an_undefined_evaluation_located_at_it() {
    let formula = "capture z: Boolean = (q(2 - c.value) = 0); always holds(true)";
    let world = world(INFINITE, &each("true"), formula);
    let outcome = run(&world, ModelCheckLimits::default()).expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("expected an undefined evaluation: {counterexample:?}");
    };
    assert_eq!(evaluation.site.position, 2);
    assert_eq!(
        evaluation.site.locus,
        UndefinedLocus::Capture("z".to_owned())
    );
    assert_eq!(
        evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    assert_eq!(prefix(&world, &outcome), [0, 1, 2]);

    // A guard no position meets (S3 refuses the spec's `c.value = 7`: the field is `Int[0, 3]`) never activates the clause: no capture is read.
    let world = self::world(INFINITE, &each("false"), formula);
    holds(&run(&world, ModelCheckLimits::default()).expect("checked"));
}

/// FR-337-AC-11: an `on origin` clause fixes its captures at position 0
/// alone, so a capture undefined only at a later value is never read.
#[trace("TC-1267", "FR-337-AC-11")]
#[test]
fn an_origin_clause_fixes_its_captures_at_position_zero() {
    let world = world(
        INFINITE,
        "on origin",
        "capture z: Boolean = (q(2 - c.value) = 0); always holds(true)",
    );
    holds(&run(&world, ModelCheckLimits::default()).expect("checked"));
}

/// FR-337-AC-12: a `holds` condition that reads a capture is refused before
/// any state is explored, naming the clause and the first capture read.
#[trace("TC-1267", "FR-337-AC-12")]
#[test]
fn a_holds_read_of_a_capture_is_refused_before_exploration() {
    // No state may be reached: a run that explored would stop at the limit.
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 0;
    // QSL-4259: a capture of a bounded integer has a finite value set, so a
    // safety run keys its obligations by it and is no longer refused: the
    // run reaches exploration and stops at the zero state limit.
    for (profile, activation, formula) in [
        (
            BOUNDED,
            each("c.value = 1"),
            "capture n: Int[0, 3] = c.value; \
             eventually[0,1] holds(n < 3 and c.value = n + 1)",
        ),
        (
            INFINITE,
            each("true"),
            "capture n: Int[0, 3] = c.value; always holds(c.value >= n)",
        ),
        (
            BOUNDED,
            "on origin".to_owned(),
            "capture n: Int[0, 3] = c.value; eventually[0,1] holds(c.value >= n)",
        ),
        (
            INFINITE,
            each("true"),
            "capture n: Int[0, 3] = c.value; capture m: Int[0, 3] = q.value; \
             always holds(c.value >= m)",
        ),
    ] {
        let world = world(profile, &activation, formula);
        let outcome =
            run(&world, limits).unwrap_or_else(|refusal| panic!("{refusal:?} for {formula}"));
        assert!(
            matches!(
                &outcome,
                ModelCheckOutcome::Stopped { stop, .. }
                    if stop.setting == Some(fsl_replay::ModelCheckLimit::MaxStates.setting())
                        && stop.bound == Some(0)
            ),
            "{outcome:?} for {formula}"
        );
    }

    // A capture with no finite value set, and any capture a liveness run
    // reads, stay refused, naming the first such capture.
    for (profile, activation, formula, expected) in [
        (
            INFINITE,
            each("true"),
            "capture n: Integer = c.value; always holds(c.value >= n)",
            "n",
        ),
        (
            INFINITE,
            each("true"),
            "capture n: Int[0, 3] = c.value; eventually holds(c.value >= n)",
            "n",
        ),
        (
            INFINITE,
            each("true"),
            "capture n: Int[0, 3] = c.value; capture m: Integer = q.value; \
             always holds(c.value >= m)",
            "m",
        ),
    ] {
        let world = world(profile, &activation, formula);
        let refusal = run(&world, limits).expect_err("a capture is read");
        let ModelCheckRefusal::CaptureRead { clause, capture } = refusal else {
            panic!("expected CaptureRead, got {refusal:?} for {formula}");
        };
        assert_eq!(clause, "C0");
        assert_eq!(capture, expected, "{formula}");
    }

    // The refusal does not mask the verdict of a clause that reads none.
    let unread = world(
        BOUNDED,
        &each("c.value = 1"),
        &format!("{UNREAD}eventually[0,1] holds(c.value = 3)"),
    );
    assert!(run(&unread, ModelCheckLimits::default()).is_ok());
}

/// FR-337-AC-12 and FR-125-AC-13 (guard): the capture refusal comes before
/// the empty-claim outcome, so a clause that reads a capture over a subject
/// with an empty `initial` list is refused `CaptureRead`, not settled
/// `NoInitialState`; a clause that reads none settles `NoInitialState`.
#[trace("TC-1267", "FR-337-AC-12", "FR-125-AC-13")]
#[test]
fn a_capture_read_is_refused_before_the_no_initial_state_outcome() {
    let no_initial = |world: &World| {
        let mut subject = world.subject(&["c"]);
        subject.simulation.initial = Vec::new();
        run_over(world, ModelCheckLimits::default(), subject)
    };
    for (profile, reads, reads_none) in [
        (
            INFINITE,
            "capture n: Integer = c.value; always holds(c.value >= n)",
            "always holds(c.value >= 0)",
        ),
        (
            INFINITE,
            "capture n: Int[0, 3] = c.value; eventually holds(c.value >= n)",
            "eventually holds(c.value = 3)",
        ),
    ] {
        let read = world(profile, &each("true"), reads);
        let refusal = no_initial(&read).expect_err("a capture is read");
        assert!(
            matches!(refusal, ModelCheckRefusal::CaptureRead { .. }),
            "{profile}: {refusal:?}"
        );
        let unread = world(profile, &each("true"), reads_none);
        let outcome = no_initial(&unread).expect("checked");
        assert!(
            matches!(
                outcome,
                ModelCheckOutcome::Undecided {
                    cause: fsl_replay::UndecidedCause::NoInitialState,
                    ..
                }
            ),
            "{profile}: {outcome:?}"
        );
    }
    // QSL-4259: a keyable capture is no longer refused, so the empty claim
    // settles `NoInitialState` as it does for a clause that reads none.
    for (profile, formula) in [
        (
            BOUNDED,
            "capture n: Int[0, 3] = c.value; eventually[0,1] holds(c.value >= n)",
        ),
        (
            INFINITE,
            "capture n: Int[0, 3] = c.value; always holds(c.value >= n)",
        ),
    ] {
        let keyed = world(profile, &each("true"), formula);
        let outcome = no_initial(&keyed).expect("a keyable capture is checked");
        assert!(
            matches!(
                outcome,
                ModelCheckOutcome::Undecided {
                    cause: fsl_replay::UndecidedCause::NoInitialState,
                    ..
                }
            ),
            "{profile}: {outcome:?}"
        );
    }
}

/// FR-337-AC-14: the activation's footprint holds `Counter::value` with the
/// `over` receiver, for a capture reading through `c` and through `q`, and
/// holds nothing without the capture; a partial-order run joins it (the
/// verdict is unchanged).
#[trace("TC-1267", "FR-337-AC-14")]
#[test]
fn a_capture_initializer_joins_the_activation_footprint() {
    use fsl_semantics::model::footprint::{FootprintObject, SymbolicLocation};

    let reads = |captures: &str| {
        let world = world(
            INFINITE,
            &each("true"),
            &format!("{captures}always holds(true)"),
        );
        let system = ModelSystem::new(
            world.subject(&["c"]).simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let node = &world.package.checked().temporal_clauses()[0];
        let letters = system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .expect("the clause has letters");
        let instance = ModelInstance {
            population: world.extra.domain.key(world.extra.domain.population),
            key: "c".to_owned(),
        };
        let start = system
            .initial_states(&crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")[0]
            .clone();
        if !captures.is_empty() {
            let root = TestRoot::new();
            let mut exec = root.exec();
            let reading = letters
                .captures(&instance, &start, &mut exec)
                .expect("the captures read");
            assert_eq!(reading, CaptureReading::Fixed);
        }
        let reads = letters
            .activation_reads(&TestRoot::new().exec())
            .expect("a footprint");
        (reads, world.extra.domain.key("Counter/value"))
    };
    let (none, _) = reads("");
    assert!(none.is_empty());
    for capture in [
        "capture n: Int[0, 3] = q.value; ",
        "capture n: Int[0, 3] = c.value; ",
    ] {
        let (found, value) = reads(capture);
        assert_eq!(
            found.into_iter().collect::<Vec<_>>(),
            [SymbolicLocation::Field {
                object: FootprintObject::Receiver,
                field: value,
            }],
            "{capture}"
        );
    }
    // A partial-order run reads the capture's footprint and settles as the
    // unreduced run does.
    let world = world(
        INFINITE,
        &each("true"),
        "capture n: Int[0, 3] = q.value; always holds(true)",
    );
    let system = ModelSystem::new(
        world.subject(&["c"]).simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("the clause has letters");
    let root = TestRoot::new();
    let mut exec = root.exec();
    let outcome = check_model(
        ModelCheckRequest {
            native_execution_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(&["c"]),
            item: ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: fsl_route::reductions::Reductions {
                partial_order: true,
                ..Default::default()
            },
        },
        &mut exec,
    )
    .expect("checked");
    assert!(
        matches!(outcome, ModelCheckOutcome::HoldsReduced { .. }),
        "{outcome:?}"
    );
}

/// FR-337-AC-12: an unbounded root is `RequiresBound`, not `CaptureRead`.
#[trace("TC-1267", "FR-337-AC-12")]
#[test]
fn an_unbounded_root_is_refused_before_a_capture_read() {
    let text = format!(
        "{}always holds(c.value >= n)",
        "capture n: Int[0, 3] = c.value; "
    );
    let world = World::new(
        model_world::Domain {
            document: crate::counter::document(true),
            ..model_world::counter()
        },
        CONTRACT,
        INFINITE,
        &[Clause {
            activation: &each("true"),
            formula: &text,
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let refusal = run(&world, ModelCheckLimits::default()).expect_err("refused");
    assert!(
        matches!(refusal, ModelCheckRefusal::RequiresBound(_)),
        "{refusal:?}"
    );
}

/// FR-337-AC-11 through the lasso reader: an infinite-trace `eventually`
/// fixes `z` at each position its guard admits and finds it undefined at
/// position 2; an `on origin` clause, whose capture is defined at position 0,
/// and a guard that never holds read none there.
#[trace("TC-1267", "FR-337-AC-11")]
#[test]
fn the_liveness_reader_fixes_captures_at_the_activation() {
    let formula = "capture z: Boolean = (q(2 - c.value) = 0); eventually holds(c.value = 3)";
    for guard in ["true", "c.value = 2"] {
        let world = world(INFINITE, &each(guard), formula);
        let outcome = run(&world, ModelCheckLimits::default()).expect("checked");
        let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
            panic!("{guard}: expected a violation, got {outcome:?}");
        };
        let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
            panic!("{guard}: expected an undefined evaluation: {counterexample:?}");
        };
        assert_eq!(evaluation.site.position, 2, "{guard}");
        assert_eq!(
            evaluation.site.locus,
            UndefinedLocus::Capture("z".to_owned())
        );
        assert_eq!(prefix(&world, &outcome), [0, 1, 2], "{guard}");
    }
    for activation in ["on origin".to_owned(), each("false")] {
        let world = world(INFINITE, &activation, formula);
        let outcome = run(&world, ModelCheckLimits::default()).expect("checked");
        assert!(
            matches!(
                outcome,
                ModelCheckOutcome::Holds {
                    certificate: fsl_replay::ProofCertificate::Component(_),
                    ..
                }
            ),
            "{activation}: {outcome:?}"
        );
    }
}

/// FR-337-AC-13: the FR-338 checker reads the captures at each state it
/// examines. A clause whose captures are defined at every reachable state
/// proves `Holds`, and its certificate is accepted; the certificate of the
/// same clause over a subject that stays at value 3, checked over a subject
/// that starts at value 2, where `z` is undefined, is rejected `BadState`.
#[trace("TC-1267", "FR-337-AC-13")]
#[test]
fn the_closure_checker_reads_the_captures_and_rejects_an_undefined_one() {
    let formula = "capture z: Boolean = (q(2 - c.value) = 0); always holds(true)";
    let check = |world: &World, certificate: &fsl_replay::ClosureCertificate| {
        let system = ModelSystem::new(
            world.subject(&["c"]).simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let node = &world.package.checked().temporal_clauses()[0];
        let letters = system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .expect("the clause has letters");
        let claim = fsl_replay::node_occurrence(node);
        let request = fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
            |subject| {
                fsl_analyze::analyze::checked_model_subject(
                    subject,
                    &crate::route::TestRoot::new().exec(),
                )
                .expect("the fixture proof bounds fit")
            },
            &world.subject(&["c"]),
            &[],
            &ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            Some(&claim),
            SmtEncodingLimits::default(),
        )
        .expect("the certificate request names the subject's package and clause");
        let request = crate::model_intake_support::with_model_certificate_provision(
            request,
            &world.package,
            &[],
        );
        let root = TestRoot::new();
        let mut exec = root.exec();
        check_closure(
            &request,
            certificate,
            &ModelCheckLimits::default(),
            &mut exec,
        )
        .expect("the request is checked")
    };
    let at_three = world_from(INFINITE, "on each (q: M::Counter)", formula, 3);
    let outcome = run(&at_three, ModelCheckLimits::default()).expect("checked");
    let ModelCheckOutcome::Holds { certificate, .. } = &outcome else {
        panic!("expected Holds, got {outcome:?}");
    };
    let fsl_replay::ProofCertificate::Closure(certificate) = certificate else {
        panic!("a safety clause holds with a closure: {certificate:?}");
    };
    assert!(!certificate.states.is_empty());
    assert!(matches!(
        check(&at_three, certificate),
        TemporalCertificateCheck::Accepted
    ));

    let at_two = world_from(INFINITE, "on each (q: M::Counter)", formula, 2);
    let TemporalCertificateCheck::Rejected(rejection) = check(&at_two, certificate) else {
        panic!("a state with an undefined capture is a bad state");
    };
    assert_eq!(rejection.rule, CertificateRule::BadState);
}

/// FR-337-AC-13: FR-128 replays AC-11's undefined-capture counterexample
/// through the production letters. The recompiled clause reads the capture
/// `z` at position 2, where `6 mod (2 - c.value)` divides by zero, and the
/// replay reproduces `UndefinedEvaluation` at position 2 located at `z`; the
/// same payload located at the activation or at position 1 settles
/// `inconclusive`.
#[trace("TC-1267", "FR-337-AC-13")]
#[test]
fn replay_reproduces_an_undefined_capture_located_at_it() {
    let formula = "capture z: Boolean = (q(2 - c.value) = 0); always holds(true)";
    let world = world(INFINITE, &each("true"), formula);
    let outcome = run(&world, ModelCheckLimits::default()).expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    let CounterexampleKind::UndefinedEvaluation(claimed) = &counterexample.kind else {
        panic!("expected an undefined evaluation: {counterexample:?}");
    };
    let document = world.extra.domain.document.as_slice();
    let node = &world.package.checked().temporal_clauses()[0];
    let identity = node.identity().clone();
    let occurrence = OccurrenceKey::new(identity.clone(), node.claim().clone());
    let subject = ModelTraceSubject {
        timed: None,
        initial: world.initial.clone(),
        universes: crate::counter::universe(&["c"]),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        stutter_closure: false,
    };
    let replay = |payload: TemporalCounterexample| {
        crate::model_intake_support::replay_model_trace(
            request(
                &world.package,
                &[],
                document,
                world.snapshot_bytes(),
                &world.extra.unit,
            ),
            &subject,
            &envelope_at(payload, identity.clone(), occurrence.clone()),
            None,
            ReplayLimits::default(),
            &filament_exact::Cancel::new(),
        )
        .expect("replays")
        .into_observations()
        .0
    };

    let fresh_payload = || {
        let ModelCheckOutcome::Violated { counterexample, .. } =
            run(&world, ModelCheckLimits::default()).expect("checked")
        else {
            panic!("the original clause has an undefined capture");
        };
        *counterexample
    };
    let reproduced = replay(fresh_payload());
    let ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Undefined(found),
        trace_position,
    } = reproduced
    else {
        panic!("the same undefined capture must reproduce")
    };
    assert_eq!(&found, claimed);
    assert_eq!(trace_position, counterexample.trace_position());
    for edit in [
        (|evaluation: &mut UndefinedEvaluation| evaluation.site.locus = UndefinedLocus::Activation)
            as fn(&mut UndefinedEvaluation),
        |evaluation| evaluation.site.locus = UndefinedLocus::Capture("other".to_owned()),
        |evaluation| evaluation.site.position = 1,
    ] {
        let mut payload = fresh_payload();
        let CounterexampleKind::UndefinedEvaluation(evaluation) = &mut payload.kind else {
            panic!("an undefined evaluation");
        };
        edit(evaluation);
        assert!(
            matches!(
                replay(payload),
                ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
            ),
            "a payload that misplaces the undefined capture is a `ReplayParity` disagreement"
        );
    }
}

/// Package activation captures retain the source route's reads, observations,
/// failures and native storage admission, including compacted trigger/capture slots.
#[trace(
    "FR-337-AC-11",
    "FR-337-AC-12",
    "FR-337-AC-14",
    "FR-940-AC-6",
    "FR-531-AC-69"
)]
#[test]
fn package_captures_join_activation_reads_and_preserve_model_outcomes() {
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::footprint::{FootprintObject, SymbolicLocation};

    for (activation, captures, formula, undefined) in [
        ("on origin", "capture n: Int[0, 3] = c.value; ", "always holds(true)", false),
        ("on each (q: M::Counter) when (true)", "capture n: Int[0, 3] = q.value; ", "always holds(true)", false),
        ("on each (q: M::Counter) when (true)", "capture savedCounter: Reference<M::Counter> = q; capture copiedCounter: Reference<M::Counter> = savedCounter; capture n: Int[0, 3] = copiedCounter.value; ", "always holds(true)", false),
        ("on each (q: M::Counter) when (true)", "capture z: Boolean = (q(2 - c.value) = 0); ", "always holds(true)", true),
        ("on each (q: M::Counter) when (false)", "capture z: Boolean = (q(2 - c.value) = 0); ", "always holds(true)", false),
        ("on origin", "capture n: Integer = c.value; ", "always holds(c.value >= n)", false),
    ] {
        let world = world(INFINITE, activation, &format!("{captures}{formula}"));
        let handoff = world.handoff();
        let bare = handoff.bare();
        let source = world.subject(&["c"]);
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let input = PackageModelInput::of_bounded(
            &bare,
            source.simulation.packages,
            ModelNormalizationLimits::default(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the package model input")
        .with_reference_budget(
            std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
                fixture.bounds(),
                fixture.storage(),
            )),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        let mut bytes = world.subject(&["c"]);
        bytes.simulation.input = input.input();
        assert!(bytes.simulation.source_package().is_none());
        let source_system = ModelSystem::new(source.simulation.clone(), &mut crate::route::TestRoot::new().exec()).expect("source system");
        let bytes_root = TestRoot::with_cancel(fixture.bounds().cancel());
        let mut bytes_exec = bytes_root.exec();
        let bytes_system = ModelSystem::new(bytes.simulation.clone(), &mut bytes_exec).expect("package system");
        let node = &world.package.checked().temporal_clauses()[0];
        let key = node.identity();
        let claim = OccurrenceKey::new(key.clone(), node.claim().clone());
        let (clause, _) = input.temporal_clause_with_source(&claim,
            filament_semantic_value::checking::CheckingLimits::default().nodes(),
            fixture.bounds(), fixture.storage())
            .expect("package model-check clause with captures");
        let source_letters = source_system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("source letters");
        let bytes_letters = bytes_system.package_clause_letters_for_use(&clause, &claim, &bytes_exec)
            .expect("package letters");
        assert_eq!(bytes_letters.captured_read(), source_letters.captured_read());
        let expected_reads = source_letters.activation_reads(&bytes_exec).expect("source reads");
        assert_eq!(expected_reads, std::collections::BTreeSet::from([
            SymbolicLocation::Field {
                object: FootprintObject::Receiver,
                field: world.extra.domain.key("Counter/value"),
            },
        ]), "initializer and earlier capture reads use the over receiver");
        assert_eq!(bytes_letters.activation_reads(&bytes_exec).expect("package reads"), expected_reads,
            "{activation} {captures}");
        let instance = ModelInstance { population: world.extra.domain.key(world.extra.domain.population),
            key: "c".to_owned() };
        let mut capture_source = source.simulation.clone();
        capture_source.universes.first_mut().expect("Counter universe")
            .keys.push("absent".to_owned());
        let mut capture_bytes = capture_source.clone();
        capture_bytes.input = input.input();
        let capture_source_system = ModelSystem::new(capture_source, &mut crate::route::TestRoot::new().exec()).expect("capture source system");
        let capture_bytes_system = ModelSystem::new(capture_bytes, &mut bytes_exec).expect("capture package system");
        let capture_source_letters = capture_source_system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("capture source letters");
        let capture_bytes_letters = capture_bytes_system.package_clause_letters_for_use(&clause, &claim, &bytes_exec)
            .expect("capture package letters");
        let read_root = TestRoot::new();
        let mut read_exec = read_root.exec();
        for key in ["c", "absent"] {
        let instance = ModelInstance { key: key.to_owned(), ..instance.clone() };
        let source_read = capture_source_letters.captures(&instance, &capture_source_system.initial_states(&crate::route::TestRoot::new().exec()).expect("the fixture native initial domain constructs")[0],
            &mut read_exec);
        let bytes_state = &capture_bytes_system.initial_states(&bytes_exec).expect("the fixture native initial domain constructs")[0];
        let bytes_read = capture_bytes_letters.captures(&instance, bytes_state,
            &mut bytes_exec);
        if key == "c" {
            assert!(matches!(&source_read, Ok(CaptureReading::Fixed)));
        } else {
            assert!(matches!(&source_read, Ok(CaptureReading::Undefined {
                cause: UndefinedCause::Family(record), ..
            }) if record.reason == filament_semantic_value::catalog::UndefinedReason::AbsentKey),
                "an admitted universe key with no object is absent-key undefined: {source_read:?}");
        }
        match (&bytes_read, &source_read) {
            (Ok(bytes), Ok(source)) => assert_eq!(bytes, source),
            _ => panic!("capture reading differs: {bytes_read:?}, {source_read:?}"),
        }
        }
        for reduced in [false, true] {
            let run = |simulation: &fsl_eval::simulation::model::ModelSimulationRequest<'_>, clause, letters, exec: &mut fsl_eval::context::EvalContext<'_>| check_model(ModelCheckRequest {
                native_execution_limits: Default::default(),
                workers: 1, temporal_clock_selections: &[],
                subject: fsl_eval::model_subject::ModelSubject {
                    simulation: simulation.clone(), proof_bounds: Vec::new(),
                },
                item: ModelCheckItem::Clause { clause, letters }, max_depth: None,
                fingerprint: None, spill_memory_ceiling_bytes: None,
                limits: ModelCheckLimits::default(), smt_encoding: Default::default(),
                smt_run: Default::default(), reductions: fsl_route::reductions::Reductions {
                    partial_order: reduced, ..Default::default() },
            }, exec);
            let expected = run(&source.simulation, node.clause(), &source_letters, &mut read_exec);
            let actual = run(&bytes.simulation, &clause, &bytes_letters, &mut bytes_exec);
            // FR-337-AC-12: keyability follows the declared capture type on
            // both routes. An Integer capture stays unkeyable even when its
            // initializer reads a bounded field.
            assert_eq!(format!("{actual:?}"), format!("{expected:?}"),
                "{activation} {captures} reduced={reduced}");
            if formula.contains("n)") {
                assert!(matches!(actual, Err(ModelCheckRefusal::CaptureRead { .. })));
            } else if undefined {
                assert!(matches!(actual, Ok(ModelCheckOutcome::Violated { ref counterexample, .. })
                    if matches!(counterexample.kind, CounterexampleKind::UndefinedEvaluation(_))));
            } else {
                assert!(matches!(actual, Ok(ModelCheckOutcome::Holds { .. } |
                    ModelCheckOutcome::HoldsReduced { .. })));
            }
        }
        let bytes_states = bytes_system.initial_states(&bytes_exec).expect("the fixture native initial domain constructs");
        let bytes_state = &bytes_states[0];
        // Read the state's observation once so the letters hold it: the held
        // storage then denies the capture's own evaluator call, not the
        // observation that precedes it.
        bytes_letters
            .captures(&instance, bytes_state, &mut bytes_exec)
            .expect("the capture reads with native storage available");
        let storage = bytes_exec.builder().clone();
        let bound = storage.bound();
        let held = storage.reserve(bound - storage.live()).expect("hold the remaining native storage");
        let denied = bytes_letters.captures(&instance, bytes_state, &mut bytes_exec);
        assert!(denied.is_err(), "capture selection must stop when original native storage is full");
        // The capture's argument admission reserves the builder storage the
        // test holds, so the original native denial comes back as the call
        // failure with its bound (FR-531-AC-69), not as a consuming-use refusal.
        let failure = bytes_letters.take_call_failure().unwrap_or_else(|| {
            panic!("the original native failure survives the letter boundary: {denied:?}")
        });
        assert!(
            matches!(
                &failure,
                filament_eval::CallFailure::Storage {
                    stop: filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::WorkspaceLimit { bound: stopped_bound, .. }
                    ),
                    ..
                } if *stopped_bound == bound
            ),
            "{failure:?}"
        );
        drop(held);
    }
}

/// FR-337-AC-12: a route that keeps no lanes (partial-order or symmetry
/// reduction) refuses a keyable capture read as well, before any state is
/// explored, so no reduction folds states a capture vector tells apart.
#[trace("TC-1267", "FR-337-AC-12")]
#[test]
fn a_reduction_over_a_keyable_capture_read_is_refused() {
    // A bounded-integer capture of an `always` safety clause: a form partial-order
    // reduction preserves, so only the capture check can refuse it.
    let world = world(
        INFINITE,
        &each("true"),
        "capture n: Int[0, 3] = c.value; always holds(c.value >= n)",
    );
    let system = ModelSystem::new(
        world.subject(&["c"]).simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("the clause has letters");
    let root = TestRoot::new();
    let mut exec = root.exec();
    let refused = check_model(
        ModelCheckRequest {
            native_execution_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(&["c"]),
            item: ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: fsl_route::reductions::Reductions {
                partial_order: true,
                ..Default::default()
            },
        },
        &mut exec,
    );
    assert!(
        matches!(&refused, Err(ModelCheckRefusal::CaptureRead { capture, .. }) if capture == "n"),
        "{refused:?}"
    );
}

/// FR-337-AC-12 (model route): a keyable capture read is decided with the
/// verdict of the clause, not only left unrefused. `n` is the value at the
/// activation: a counter that only grows never falls below it, and falls
/// above it at the next position. Its exhaustive proof carries the capture
/// vector used by every activation.
#[trace("TC-1267", "FR-337-AC-12")]
#[test]
fn fr_337_ac_12_keyable_capture_vectors_are_decided() {
    let kept = world(
        INFINITE,
        &each("true"),
        "capture n: Int[0, 3] = c.value; always holds(c.value >= n)",
    );
    let outcome = run(&kept, ModelCheckLimits::default()).expect("a keyable capture is checked");
    assert!(
        matches!(&outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );

    let broken = world(
        INFINITE,
        &each("true"),
        "capture n: Int[0, 3] = c.value; always holds(c.value <= n)",
    );
    let outcome = run(&broken, ModelCheckLimits::default()).expect("a keyable capture is checked");
    assert_eq!(prefix(&broken, &outcome), [0, 1]);

    let bounded = world(
        BOUNDED,
        &each("true"),
        "capture n: Int[0, 3] = c.value; eventually[1, 1] holds(c.value = n)",
    );
    let outcome = run(&bounded, ModelCheckLimits::default()).expect("a keyable capture is checked");
    assert_eq!(prefix(&bounded, &outcome), [0, 1]);

    let keyed = world(
        BOUNDED,
        &each("c.value = 1"),
        "capture n: Int[0, 3] = c.value; eventually[0,1] holds(n < 3 and c.value = n + 1)",
    );
    let literal = world(
        BOUNDED,
        &each("c.value = 1"),
        "eventually[0,1] holds(1 < 3 and c.value = 1 + 1)",
    );
    let keyed_outcome =
        run(&keyed, ModelCheckLimits::default()).expect("keyed bounded clause runs");
    let literal_outcome =
        run(&literal, ModelCheckLimits::default()).expect("literal bounded clause runs");
    // Both clauses are proved: certification is independent of the verdict.
    assert!(
        matches!(
            keyed_outcome,
            ModelCheckOutcome::Holds { .. } | ModelCheckOutcome::HoldsReduced { .. }
        ),
        "{keyed_outcome:?}"
    );
    assert!(
        matches!(
            literal_outcome,
            ModelCheckOutcome::Holds { .. } | ModelCheckOutcome::HoldsReduced { .. }
        ),
        "{literal_outcome:?}"
    );
    // TP-2 requires an explicit finite interval. The unqualified `always`
    // clause is exercised under the infinite profile by AC-27 below.
    for captures in [
        "capture n: Int[0, 3] = c.value; always[0,3] holds(c.value >= n)",
        "always[0,3] holds(c.value >= 0)",
    ] {
        let origin = world(BOUNDED, "on origin", captures);
        let outcome = run(&origin, ModelCheckLimits::default()).expect("bounded origin runs");
        assert!(
            matches!(
                outcome,
                ModelCheckOutcome::Holds { .. } | ModelCheckOutcome::HoldsReduced { .. }
            ),
            "{outcome:?}"
        );
    }
    for (activation, formula, name) in [
        // Equality keeps Integer arithmetic in Integer rather than requiring
        // the unbounded `n + 1` to prove the field's Int[0, 3] range.
        (each("c.value = 1"), "capture n: Integer = c.value; eventually[0,1] holds(n < 3 and convert<Integer>(c.value) = n + 1)", "n"),
        ("on origin".to_owned(), "capture n: Integer = c.value; always holds(c.value >= n)", "n"),
        ("on origin".to_owned(), "capture ignored: Int[0, 3] = c.value; capture second: Integer = c.value; always holds(c.value >= second)", "second"),
    ] {
        let profile = if formula.contains("eventually") { BOUNDED } else { INFINITE };
        let unkeyable = world(profile, &activation, formula);
        assert!(matches!(run(&unkeyable, ModelCheckLimits::default()),
            Err(ModelCheckRefusal::CaptureRead { capture, .. }) if capture == name));
    }
}

fn check_capture_closure(
    world: &World,
    certificate: &fsl_replay::ClosureCertificate,
) -> TemporalCertificateCheck {
    let subject = world.subject(&["c"]);
    let system = ModelSystem::new(
        subject.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("subject admits");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("clause letters");
    let claim = fsl_replay::node_occurrence(node);
    let request = ModelCheckRequest::certificate_request_over(
        |subject| {
            fsl_analyze::analyze::checked_model_subject(
                subject,
                &crate::route::TestRoot::new().exec(),
            )
            .expect("the fixture proof bounds fit")
        },
        &subject,
        &[],
        &ModelCheckItem::Clause {
            clause: node.clause(),
            letters: &letters,
        },
        Some(&claim),
        SmtEncodingLimits::default(),
    )
    .expect("request names clause");
    let request =
        crate::model_intake_support::with_model_certificate_provision(request, &world.package, &[]);
    let root = TestRoot::new();
    let mut exec = root.exec();
    check_closure(
        &request,
        certificate,
        &ModelCheckLimits::default(),
        &mut exec,
    )
    .expect("certificate check completes")
}

/// Capture-vector encoding retains the consuming operation's identity budget,
/// including its typed limit result rather than an internal invariant fault.
#[trace("FR-259-AC-7", "FR-338-AC-27")]
#[test]
fn capture_vector_values_preserve_the_identity_byte_limit() {
    let world = world(
        INFINITE,
        "on origin",
        "capture n: Int[0, 3] = c.value; always holds(c.value >= n)",
    );
    let subject = world.subject(&["c"]);
    let system = ModelSystem::new(
        subject.simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("subject admits");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("production letters");
    let instance = ModelInstance {
        population: world.extra.domain.key(world.extra.domain.population),
        key: "c".to_owned(),
    };
    let states = system
        .initial_states(&crate::route::TestRoot::new().exec())
        .expect("initial domain");
    let state = states.first().expect("initial state");
    let root = TestRoot::new();
    let mut exec = root.exec();
    let (reading, values) = letters
        .capture_values(&instance, state, &mut exec)
        .expect("captures fixed");
    assert_eq!(reading, CaptureReading::Fixed);
    let tiny = system
        .clause_letters_with_identity(
            node,
            filament_semantic_value::identity_limits::IdentityLimits { input_bytes: 3 },
            &crate::route::TestRoot::new().exec(),
        )
        .expect("tiny identity allowance is admitted");
    let stop = tiny
        .capture_vector_values(&values, false)
        .expect_err("capture encoding exceeds three bytes");
    let fsl_eval::model_subject::AtomStop::Encoding(
        fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
    ) = &stop
    else {
        panic!("capture encoding must preserve the typed identity-byte limit: {stop:?}");
    };
    assert_eq!(limit.setting(), fsl_foundation::Setting::IdentityInputBytes);
    assert_eq!(limit.configured_bound(), 3);
}

#[trace("TC-525", "FR-338-AC-27", "FR-337-AC-12")]
#[test]
fn fr_338_ac_27_model_capture_vectors_are_certified_and_checked() {
    let world = world(
        INFINITE,
        "on origin",
        "capture n: Int[0, 3] = c.value; always holds(c.value >= n)",
    );
    let outcome = run(&world, ModelCheckLimits::default()).expect("keyable origin capture runs");
    let ModelCheckOutcome::Holds {
        certificate: fsl_replay::ProofCertificate::Closure(certificate),
        ..
    } = outcome
    else {
        panic!("expected capture certificate: {outcome:?}");
    };
    assert!(!certificate.states.is_empty());
    assert!(matches!(
        check_capture_closure(&world, &certificate),
        TemporalCertificateCheck::Accepted
    ));
    for state in &certificate.states {
        let key: serde_json::Value =
            serde_json::from_slice(state.automaton_state.as_bytes()).expect("canonical key");
        for branch in key[2][1].as_array().expect("safety branches") {
            for obligation in branch[0].as_array().expect("obligations") {
                let cv = obligation
                    .as_array()
                    .expect("obligation array")
                    .last()
                    .expect("cv");
                assert_eq!(cv[0], "captures");
                assert_eq!(cv[1].as_array().expect("read captures").len(), 1);
                assert_eq!(cv[1][0][1], json!({"type":"integer", "value":"0"}));
                assert!(cv[2].is_null());
            }
        }
    }
    for edit in 0..3 {
        let mut forged = certificate.clone();
        for state in &mut forged.states {
            let mut key: serde_json::Value =
                serde_json::from_slice(state.automaton_state.as_bytes()).expect("key");
            for branch in key[2][1].as_array_mut().expect("branches") {
                for obligation in branch[0].as_array_mut().expect("obligations") {
                    let obligation = obligation.as_array_mut().expect("obligation");
                    if edit == 1 {
                        obligation.pop();
                    } else {
                        let cv = obligation.last_mut().expect("cv");
                        if edit == 0 {
                            cv[1][0][1] = json!({"type":"integer","value":"1"});
                        } else {
                            let extra = cv[1][0].clone();
                            cv[1].as_array_mut().expect("values").push(extra);
                        }
                    }
                }
            }
            state.automaton_state = fsl_eval::automaton::AutomatonStateKey::imported(
                filament_canonical::to_vec(
                    &key,
                    filament_canonical::Limits::new(
                        filament_semantic_value::identity_limits::IdentityLimits::default()
                            .input_bytes,
                    ),
                )
                .expect("canonical forgery"),
            );
        }
        let TemporalCertificateCheck::Rejected(rejection) = check_capture_closure(&world, &forged)
        else {
            panic!("edit {edit} must be rejected");
        };
        assert_eq!(
            rejection.rule,
            CertificateRule::ShapeMismatch,
            "edit {edit}"
        );
        let first = forged.states.iter().min().expect("forged states");
        assert!(
            matches!(&rejection.at, fsl_replay::CertificateLocus::ProductState(found)
            if found == first),
            "edit {edit}"
        );
    }

    let plain = self::world(INFINITE, "on origin", "always holds(c.value >= 0)");
    let plain_outcome = run(&plain, ModelCheckLimits::default()).expect("plain clause runs");
    let ModelCheckOutcome::Holds {
        certificate: fsl_replay::ProofCertificate::Closure(plain_certificate),
        ..
    } = plain_outcome
    else {
        panic!("expected plain certificate");
    };
    for state in &plain_certificate.states {
        let key: serde_json::Value =
            serde_json::from_slice(state.automaton_state.as_bytes()).expect("plain key");
        let golden = json!([
            "filament.automaton-state-key/v1",
            key[1].clone(),
            ["safety", [[[[[], "positive"]], [], [], []]]]
        ]);
        assert_eq!(
            state.automaton_state.as_bytes(),
            filament_canonical::to_vec(
                &golden,
                filament_canonical::Limits::new(
                    filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes
                )
            )
            .expect("pre-capture key spelling")
        );
    }
}
