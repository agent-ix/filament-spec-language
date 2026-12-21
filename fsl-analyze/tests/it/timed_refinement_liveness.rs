// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-430 "Timed refinement" (TC-1170), the liveness half: FR-143's
//! second phase on EN-6's symbolic product reads only time-divergent
//! concrete behaviours (ADR-026 TS-4), so only a loop with positive total
//! delay refutes (EZ-6).

use crate::route::TestRoot;
use filament_exact::Rational;
use fsl_analyze::zone_check::{
    check_timed_refinement, TimedLivenessHalf, TimedLivenessOutcome, TimedRefinementOutcome,
    TimedRefinementUndecided, TimedSafetyOutcome, ZoneUndecided,
};
use fsl_replay::{
    replay_timed_refinement_trace, Lasso, ModelTraceRefusal, RefinementFailure,
    RefinementTraceSettlement, ReplayRefusal, TemporalCounterexample,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use crate::timed_refinement::{
    analyzed, certificate_request, obligation, refinement, refinement_provisions, replay,
    replay_attempt, safety_request,
};
use crate::timed_world::{document, refining, renamed_package, Refining, DENSE};

/// FR-430-AC-5's `Req`: `send` with the precondition `not self.sent` (here
/// `inflight`), and `ensure fair weak Req::send`.
fn req() -> Vec<u8> {
    renamed_package(&document(&[], &[("send", &["inflight"])]), "test/req")
}

/// FR-430-AC-5's `TReq` refining `Req`: `send` with the precondition
/// `not self.sent` (and, when `guarded`, AC-1's guard `x >= 1`, an extra
/// TD-6 case outside AC-5), and `poll`
/// (precondition `not self.sent`, reset `x`) mapped to a stutter; with
/// `invariant`, the time invariant `when not self.sent { x <= 0 }`.
fn polling(guarded: bool, invariant: bool) -> Refining {
    let model = document(&["x"], &[("send", &["inflight"]), ("poll", &["x"])]);
    let guard = if guarded { " and self.x >= 1 ms" } else { "" };
    let contracts = format!(
        "pre ASendable using v on A::Call::send {{ not self.inflight }}\n\
         post ASend using v on A::Call::send {{ self.inflight }}\n\
         pre MSend using v on M::Call::send {{ not self.inflight{guard} }}\n\
         post MSent using v on M::Call::send {{ self.inflight }}\n\
         pre MPoll using v on M::Call::poll {{ not self.inflight }}\n\
         post MPolled using v on M::Call::poll {{ self.x = 0 ms }}\n"
    );
    let wait = if invariant {
        "time invariant Wait when { not self.inflight } { self.x <= 0 ms }\n"
    } else {
        ""
    };
    let body = refinement("self.inflight").replace(
        "step M::Call::send -> A::Call::send(self);",
        "step M::Call::send -> A::Call::send(self);\n\
         step M::Call::poll -> stutter;\n\
         ensure fair weak A::Call::send;",
    );
    refining(&req(), &model, &format!("{DENSE}{contracts}{wait}{body}"))
        .unwrap_or_else(|refusals| panic!("{refusals:?}"))
}

/// Both halves of `world`'s one refinement.
fn check(world: &Refining) -> TimedRefinementOutcome<serde_json::Value> {
    check_timed_refinement(safety_request(world), &mut TestRoot::new().exec())
        .unwrap_or_else(|error| std::panic::panic_any(error))
}

/// FR-430-AC-5: without the time invariant, the `poll` loop at
/// `sent = false` admits a positive delay and never takes `send`, which
/// is enabled throughout: the liveness half returns `Violated` with an
/// empty stem, a loop of one `poll` step whose delay is 1 (its delay set
/// is every positive rational, unbounded, so ADR-026 EZ-8 picks its lower
/// end 0 plus one unit) and failure `Divergence{constraint: send}`, beside
/// safety `Holds`; the lasso replays through FR-241's delays.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_positive_delay_loop_that_never_takes_an_enabled_abstract_class_refutes() {
    let world = polling(false, false);
    let outcome = check(&world);
    assert!(matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }));
    let Some(TimedLivenessHalf::Checked(TimedLivenessOutcome::Violated { counterexample, .. })) =
        outcome.liveness
    else {
        panic!("the liveness half is violated: {:?}", outcome.liveness);
    };
    assert_eq!(counterexample.initial_state, 0);
    assert_eq!(
        counterexample.lasso,
        Some(Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        })
    );
    let loop_steps: Vec<(bool, Option<Rational>)> = counterexample
        .prefix
        .iter()
        .map(|step| {
            (
                step.transition.operation().contains("/Call/poll\""),
                step.delay.as_ref().map(FixtureCheckedCopy::fixture_copy),
            )
        })
        .collect();
    assert_eq!(loop_steps, [(true, Some(fixture_rational(1, 1)))]);
    let [facts] = world.package.checker_record().refinement_facts() else {
        panic!("one refinement's facts");
    };
    let constraint = facts
        .abstract_operation_fairness()
        .next()
        .expect("the ensure row")
        .clone();
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::Divergence {
            constraint: Some(constraint.clone()),
            protocol_class: None,
        })
    );
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::Divergence { .. },
            ..
        }
    ));
}

/// FR-430-AC-5 at replay (FR-237 "Lasso" over time): the same lasso with
/// its loop's delay set to 0 is refused `LoopZeroDelay`, since a loop with
/// no total delay is no time-divergent behaviour.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_refinement_lasso_with_no_loop_delay_is_refused_at_replay() {
    let world = polling(false, false);
    let Some(TimedLivenessHalf::Checked(TimedLivenessOutcome::Violated { counterexample, .. })) =
        check(&world).liveness
    else {
        panic!("the liveness half is violated");
    };
    let mut forged = *counterexample;
    forged.prefix[0].delay = Some(fixture_rational(0, 1));
    let refusal = replay_timed_refinement_trace(
        &crate::timed_refinement::replay_request(&world, vec![world.abstract_initial.clone()]),
        &forged,
        fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("a zero-delay loop is refused");
    assert!(
        matches!(
            &refusal,
            ReplayRefusal::ModelTrace(trace)
                if matches!(**trace, ModelTraceRefusal::LoopZeroDelay { entry: 0 })
        ),
        "{refusal:?}"
    );
}

/// FR-430-AC-5: with the time invariant `when not self.sent { x <= 0 }`,
/// the `poll` loop at `sent = false` has total delay 0, so it does not
/// refute; the subject still admits a time-divergent behaviour (`send` at
/// once, then the idle tail), and the liveness half returns
/// `Checked(Holds)` beside safety `Holds`.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_zero_delay_loop_does_not_refute() {
    let outcome = check(&polling(false, true));
    assert!(matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }));
    assert!(
        matches!(
            outcome.liveness,
            Some(TimedLivenessHalf::Checked(
                TimedLivenessOutcome::Holds { .. }
            ))
        ),
        "the liveness half holds: {:?}",
        outcome.liveness
    );
}

/// ADR-026 TD-6 beside FR-430-AC-5: with `send` guarded `x >= 1` and the
/// time invariant `when not self.sent { x <= 0 }`, `send` is never enabled
/// and the only behaviour is the zero-delay `poll` loop, so the subject
/// admits no time-divergent behaviour: the safety half settles
/// `NoAdmittedBehaviour`, a vacuous `Holds` never proving, and the
/// liveness half does not run.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_subject_with_only_a_zero_delay_loop_admits_no_behaviour() {
    let outcome = check(&polling(true, true));
    assert!(
        matches!(
            outcome.safety,
            TimedSafetyOutcome::Undecided {
                cause: TimedRefinementUndecided::Zone(ZoneUndecided::NoAdmittedBehaviour),
                ..
            }
        ),
        "{:?}",
        outcome.safety
    );
    assert!(outcome.liveness.is_none());
}

/// The abstract `send` contracts of FR-430-AC-5's `Req`.
const ASEND: &str = "pre ASendable using v on A::Call::send { not self.inflight }\n\
                     post ASend using v on A::Call::send { self.inflight }\n";

/// A refinement of `A` (operations `abstract_ops`) by `M` (clocks
/// `clocks`, operations `ops`) under the time declaration `time`, with
/// `contracts` and, after the `send` step row, `rows`; `late` and
/// `retried` map to `false`.
fn world_of(
    clocks: &[&str],
    ops: &[(&str, &[&str])],
    abstract_ops: &[(&str, &[&str])],
    time: &str,
    contracts: &str,
    rows: &str,
) -> Refining {
    let abstract_model = renamed_package(&document(&[], abstract_ops), "test/req");
    let model = document(clocks, ops);
    let body = refinement("self.inflight")
        .replace("late = self.late", "late = false")
        .replace("retried = self.retried", "retried = false")
        .replace(
            "step M::Call::send -> A::Call::send(self);",
            &format!("step M::Call::send -> A::Call::send(self);\n{rows}"),
        );
    refining(
        &abstract_model,
        &model,
        &format!("{time}{ASEND}{contracts}{body}"),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"))
}

/// FR-899-AC-9's abstract `Req` has a hidden Boolean `h`; the concrete
/// polling loop cannot take `send`, and the caller chooses the admitted
/// hidden initial valuations and fairness strength.
fn hidden_timed_world(values: &[bool], strength: &str, invariant: bool) -> Refining {
    hidden_timed_world_with(
        values,
        &format!("ensure fair {strength} A::Call::send;"),
        invariant,
        false,
    )
}

/// The hidden-field timed world with the fairness rows `ensures`. With
/// `extra`, the abstract model also has `idle`, enabled only where `h` holds,
/// and `nudge`, enabled everywhere the call is not in flight; neither is
/// ever taken by the concrete polling loop.
fn hidden_timed_world_with(
    values: &[bool],
    ensures: &str,
    invariant: bool,
    extra: bool,
) -> Refining {
    let abstract_operations: &[(&str, &[&str])] = if extra {
        &[
            ("send", &["inflight"]),
            ("idle", &["inflight"]),
            ("nudge", &["inflight"]),
        ]
    } else {
        &[("send", &["inflight"])]
    };
    let mut abstract_document: serde_json::Value =
        serde_json::from_slice(&document(&[], abstract_operations)).expect("abstract package JSON");
    abstract_document["types"][1]["fields"]
        .as_array_mut()
        .expect("abstract object fields")
        .push(crate::timed_world::wire_field(
            "h",
            "ix://filament/native/Boolean",
        ));
    let abstract_document =
        renamed_package(&abstract_document.to_string().into_bytes(), "test/req");
    let concrete = document(&["x"], &[("send", &["inflight"]), ("poll", &["x"])]);
    let extra_contracts = if extra {
        "pre AIdleable using v on A::Call::idle { self.h }\n\
         post AIdled using v on A::Call::idle { self.inflight = pre(self.inflight) }\n\
         pre ANudgeable using v on A::Call::nudge { not self.inflight }\n\
         post ANudged using v on A::Call::nudge { self.inflight = pre(self.inflight) }\n"
    } else {
        ""
    };
    let contracts = format!(
        "pre ASendable using v on A::Call::send {{ not self.inflight and not self.h }}\n\
         post ASend using v on A::Call::send {{ self.inflight }}\n\
         {extra_contracts}\
         pre MSend using v on M::Call::send {{ not self.inflight }}\n\
         post MSent using v on M::Call::send {{ self.inflight }}\n\
         pre MPoll using v on M::Call::poll {{ not self.inflight }}\n\
         post MPolled using v on M::Call::poll {{ self.x = 0 ms }}\n"
    );
    let wait = if invariant {
        "time invariant Wait when { not self.inflight } { self.x <= 0 ms }\n"
    } else {
        ""
    };
    let body = refinement("self.inflight").replace(
        "step M::Call::send -> A::Call::send(self);",
        &format!(
            "step M::Call::send -> A::Call::send(self);\n\
             step M::Call::poll -> stutter;\n\
             {ensures}"
        ),
    );
    refining(
        &abstract_document,
        &concrete,
        &format!("{DENSE}{contracts}{wait}{body}"),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"))
    .with_abstract_hidden_initials(&abstract_document, values)
}

/// The liveness half's violation of `outcome`, beside safety `Holds`.
fn violation(outcome: TimedRefinementOutcome<serde_json::Value>) -> TemporalCounterexample {
    assert!(
        matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }),
        "{:?}",
        outcome.safety
    );
    match outcome.liveness {
        Some(TimedLivenessHalf::Checked(TimedLivenessOutcome::Violated {
            counterexample, ..
        })) => *counterexample,
        other => panic!("the liveness half is violated: {other:?}"),
    }
}

/// The operation names of `counterexample`'s steps.
fn names(counterexample: &TemporalCounterexample) -> Vec<String> {
    counterexample
        .prefix
        .iter()
        .map(|step| {
            let operation = step.transition.operation();
            let name = operation.rsplit("/Call/").next().unwrap_or_default();
            name.split('"').next().unwrap_or_default().to_owned()
        })
        .collect()
}

const POLL: &str = "pre MSend using v on M::Call::send { not self.inflight }\n\
                    post MSent using v on M::Call::send { self.inflight }\n\
                    pre MPoll using v on M::Call::poll { not self.inflight }\n\
                    post MPolled using v on M::Call::poll { self.x = 0 ms }\n";

/// SR-1702001 FND-001: the liveness half's counts are its own product's:
/// the AC-5 violation's product, with the divergence clock and its delay
/// edges, stores more symbolic states than the safety half's.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn the_liveness_half_counts_its_own_product() {
    let outcome = check(&polling(false, false));
    let TimedSafetyOutcome::Holds { stats: safety, .. } = outcome.safety else {
        panic!("the safety half holds");
    };
    let Some(TimedLivenessHalf::Checked(TimedLivenessOutcome::Violated { stats, .. })) =
        outcome.liveness
    else {
        panic!("the liveness half is violated");
    };
    assert!(
        stats.symbolic_states > safety.symbolic_states,
        "{stats:?} {safety:?}"
    );
    assert!(stats.retained_edges > 0);
}

/// FR-143 over `F_C` (FR-232 over time): with `assume fair weak
/// M::Call::send`, the `poll` loop leaves the unguarded `send` enabled
/// throughout and never takes it, so it is unfair and does not refute: the
/// liveness half holds.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_loop_unfair_to_a_concrete_constraint_does_not_refute() {
    let world = world_of(
        &["x"],
        &[("send", &["inflight"]), ("poll", &["x"])],
        &[("send", &["inflight"])],
        DENSE,
        POLL,
        "step M::Call::poll -> stutter;\nassume fair weak M::Call::send;\n\
         ensure fair weak A::Call::send;",
    );
    let outcome = check(&world);
    assert!(
        matches!(
            outcome.liveness,
            Some(TimedLivenessHalf::Checked(
                TimedLivenessOutcome::Holds { .. }
            ))
        ),
        "{:?}",
        outcome.liveness
    );
}

/// FR-143 over `F_C`: `tick` (guard `x <= 0`) under `assume fair weak
/// M::Call::tick` is enabled only at the instant after each `poll`, so a
/// fair loop takes it; the loop of `poll` and `tick` with positive delay
/// still never takes `send`: `Divergence`, replayed.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_loop_fair_to_a_concrete_constraint_refutes() {
    let world = world_of(
        &["x"],
        &[("send", &["inflight"]), ("poll", &["x"]), ("tick", &[])],
        &[("send", &["inflight"])],
        DENSE,
        &format!(
            "{POLL}pre MTick using v on M::Call::tick {{ not self.inflight and self.x <= 0 ms }}\n"
        ),
        "step M::Call::poll -> stutter;\nstep M::Call::tick -> stutter;\n\
         assume fair weak M::Call::tick;\nensure fair weak A::Call::send;",
    );
    let counterexample = violation(check(&world));
    let entry = counterexample.lasso.as_ref().expect("a lasso").entry;
    assert!(names(&counterexample)[entry..].contains(&"tick".to_owned()));
    assert!(matches!(
        counterexample.refinement,
        Some(RefinementFailure::Divergence { .. })
    ));
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced { .. }
    ));
}

/// FR-143: a loop of `ping`, which maps to the abstract `ping`, takes an
/// abstract step on every pass but never `send`, which is enabled
/// throughout: `AbstractUnfair{constraint: send}`, replayed.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_loop_of_other_abstract_steps_is_abstract_unfair() {
    let world = world_of(
        &["x"],
        &[("send", &["inflight"]), ("ping", &["x"])],
        &[("send", &["inflight"]), ("ping", &[])],
        DENSE,
        "pre MSend using v on M::Call::send { not self.inflight }\n\
         post MSent using v on M::Call::send { self.inflight }\n\
         pre MPing using v on M::Call::ping { not self.inflight }\n\
         post MPinged using v on M::Call::ping { self.x = 0 ms }\n",
        "step M::Call::ping -> A::Call::ping(self);\nensure fair weak A::Call::send;",
    );
    let counterexample = violation(check(&world));
    assert!(names(&counterexample).iter().all(|name| name == "ping"));
    assert!(
        matches!(
            counterexample.refinement,
            Some(RefinementFailure::AbstractUnfair { .. })
        ),
        "{:?}",
        counterexample.refinement
    );
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::AbstractUnfair { .. },
            ..
        }
    ));
}

/// The shortest stem: `start` (to `late`) then the `poll` loop, which
/// `late` enables. The search's stem to the loop ends with a `poll` that
/// the loop repeats; rolled back, the lasso is `start` then a loop of one
/// `poll`, entered at position 1, and it replays.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_lasso_is_rolled_back_to_its_shortest_stem() {
    let world = world_of(
        &["x"],
        &[
            ("send", &["inflight"]),
            ("poll", &["x"]),
            ("start", &["late"]),
        ],
        &[("send", &["inflight"])],
        DENSE,
        "pre MSend using v on M::Call::send { not self.inflight }\n\
         post MSent using v on M::Call::send { self.inflight }\n\
         pre MPoll using v on M::Call::poll { not self.inflight and self.late }\n\
         post MPolled using v on M::Call::poll { self.x = 0 ms }\n\
         pre MStart using v on M::Call::start { not self.late }\n\
         post MStarted using v on M::Call::start { self.late }\n",
        "step M::Call::poll -> stutter;\nstep M::Call::start -> stutter;\n\
         ensure fair weak A::Call::send;",
    );
    let counterexample = violation(check(&world));
    assert_eq!(names(&counterexample), ["start", "poll"]);
    assert_eq!(
        counterexample.lasso,
        Some(Lasso {
            entry: 1,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        })
    );
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::Divergence { .. },
            ..
        }
    ));
}

/// FR-231's idle tail: a quiescent state (no time invariant, not urgent)
/// may idle forever with time diverging. The initial state is one, and
/// idling there never takes `send`, which is enabled throughout: a lasso of
/// the terminal stutter at position 0, `Divergence`, replayed.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn an_idle_tail_that_never_takes_an_enabled_class_refutes() {
    let world = world_of(
        &["x"],
        &[("send", &["inflight"])],
        &[("send", &["inflight"])],
        DENSE,
        "pre MSend using v on M::Call::send { not self.inflight }\n\
         post MSent using v on M::Call::send { self.inflight }\n",
        "ensure fair weak A::Call::send;",
    );
    let counterexample = violation(check(&world));
    assert!(counterexample.prefix.is_empty());
    assert_eq!(
        counterexample.lasso,
        Some(Lasso {
            entry: 0,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        })
    );
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::Divergence { .. },
            ..
        }
    ));
}

/// Strong abstract fairness refutes the time-divergent poll loop. Poll
/// maps to an abstract stutter, so replay must reproduce divergence.
#[trace("TC-1170", "FR-899-AC-9", "FR-145-AC-11")]
#[test]
fn the_timed_liveness_half_honours_strong_abstract_fairness() {
    let rows = "step M::Call::poll -> stutter;\nensure fair strong A::Call::send;";
    let strong = world_of(
        &["x"],
        &[("send", &["inflight"]), ("poll", &["x"])],
        &[("send", &["inflight"])],
        DENSE,
        POLL,
        rows,
    );
    let Some(TimedLivenessHalf::Checked(TimedLivenessOutcome::Violated { counterexample, .. })) =
        check(&strong).liveness
    else {
        panic!("strong fairness refutes the timed liveness half");
    };
    let Some(
        recorded @ RefinementFailure::Divergence {
            constraint: Some(constraint),
            protocol_class: None,
        },
    ) = counterexample.refinement.as_ref()
    else {
        panic!("strong fairness failure: {:?}", counterexample.refinement);
    };
    assert_eq!(
        constraint.kind(),
        filament_semantic_value::fairness::FairnessKind::Strong
    );
    let lasso = counterexample
        .lasso
        .as_ref()
        .expect("a strong fairness lasso");
    assert!(!lasso.terminal_stutter);
    assert_eq!(&names(&counterexample)[lasso.entry..], &["poll"]);
    let replayed = replay(&strong, &counterexample);
    let RefinementTraceSettlement::Reproduced { failure, .. } = replayed else {
        panic!("strong fairness replay: {replayed:?}");
    };
    assert_eq!(&failure, recorded);
    let model = document(&["x"], &[("send", &["inflight"]), ("poll", &["x"])]);
    let body = refinement("self.inflight")
        .replace(" late = self.late;", "")
        .replace("retried = self.retried", "retried = false")
        .replace(
            "step M::Call::send -> A::Call::send(self);",
            "step M::Call::send -> A::Call::send(self);\nstep M::Call::poll -> stutter;\n\
             ensure fair weak A::Call::send;",
        );
    let hidden = refining(&req(), &model, &format!("{DENSE}{ASEND}{POLL}{body}"))
        .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let counterexample = violation(check(&hidden));
    assert!(matches!(
        counterexample.refinement,
        Some(RefinementFailure::HiddenUnfair { .. })
    ));
    assert!(matches!(
        replay(&hidden, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::HiddenUnfair { .. },
            ..
        }
    ));
}

/// FR-899-AC-9: with free initial `h`, the candidate with `h = true` has
/// `send` disabled, so the weak fairness obligation has a coherent fair run.
/// The dense product's fair component holds more than one loop (a delay and a
/// poll leave each position), and each has a fair candidate run, so the half
/// holds.
#[trace("TC-2536", "FR-899-AC-9")]
#[test]
fn timed_hidden_free_initial_valuation_holds_over_every_fair_loop() {
    let outcome = check(&hidden_timed_world(&[false, true], "weak", false));
    assert!(matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }));
    assert!(
        matches!(
            outcome.liveness,
            Some(TimedLivenessHalf::Checked(
                TimedLivenessOutcome::Holds { .. }
            ))
        ),
        "{:?}",
        outcome.liveness
    );
}

/// FR-899-AC-9: fixing `h = false` leaves `send` continuously enabled; the
/// positive-delay poll lasso is hidden-unfair and can be replayed.
#[trace("TC-2536", "FR-899-AC-9")]
#[test]
fn timed_hidden_false_initial_has_replayable_positive_delay_unfair_lasso() {
    let world = hidden_timed_world(&[false], "weak", false);
    let counterexample = violation(check(&world));
    assert_eq!(names(&counterexample), ["poll"]);
    assert_eq!(counterexample.prefix[0].delay, Some(fixture_rational(1, 1)));
    assert!(matches!(
        counterexample.refinement,
        Some(RefinementFailure::HiddenUnfair { .. })
    ));
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::HiddenUnfair { .. },
            ..
        }
    ));
}

/// FR-899-AC-9: strong `send` fairness rejects the positive-delay poll loop
/// when no invariant prevents time from diverging.
#[trace("TC-2536", "FR-899-AC-9")]
#[test]
fn timed_hidden_strong_send_without_invariant_is_violated() {
    let counterexample = violation(check(&hidden_timed_world(&[false], "strong", false)));
    assert!(matches!(
        counterexample.refinement,
        Some(RefinementFailure::HiddenUnfair { constraint })
            if constraint.kind() == filament_semantic_value::fairness::FairnessKind::Strong
    ));
}

/// FR-899-AC-9: the invariant bounds the non-taking loop to zero delay, so
/// strong fairness has no time-divergent hidden-unfair witness: the half
/// holds.
#[trace("TC-2536", "FR-899-AC-9")]
#[test]
fn timed_hidden_strong_send_with_invariant_holds() {
    let outcome = check(&hidden_timed_world(&[false], "strong", true));
    assert!(matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }));
    assert!(
        matches!(
            outcome.liveness,
            Some(TimedLivenessHalf::Checked(
                TimedLivenessOutcome::Holds { .. }
            ))
        ),
        "{:?}",
        outcome.liveness
    );
}

/// The hidden-unfair constraint's operation name in `counterexample`.
fn hidden_unfair_name(counterexample: &TemporalCounterexample) -> String {
    match counterexample.refinement.as_ref() {
        Some(RefinementFailure::HiddenUnfair { constraint }) => {
            constraint.operation().name().to_owned()
        }
        other => panic!("a hidden-unfair failure: {other:?}"),
    }
}

/// naming over a timed subject: `send` holds alone at `h = true`
/// (where it is disabled), `idle` holds alone at `h = false` (where it is
/// disabled), no candidate satisfies both, and `nudge` is enabled and never
/// taken at every candidate. The first constraint every candidate cycle
/// violates is `nudge`, so it is named, and replay reproduces that name and
/// refuses the least-prefix name `idle`.
#[trace("TC-2536")]
#[test]
fn timed_hidden_naming_takes_the_first_constraint_every_candidate_cycle_violates() {
    let world = hidden_timed_world_with(
        &[false, true],
        "ensure fair weak A::Call::send;\nensure fair weak A::Call::idle;\n\
         ensure fair weak A::Call::nudge;",
        false,
        true,
    );
    let counterexample = violation(check(&world));
    assert_eq!(hidden_unfair_name(&counterexample), "nudge");
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::HiddenUnfair { .. },
            ..
        }
    ));
    let idle = world_constraint(&world, "idle");
    let mut renamed = counterexample.fixture_copy();
    renamed.refinement = Some(RefinementFailure::HiddenUnfair { constraint: idle });
    assert!(
        !matches!(
            replay_attempt(&world, &renamed),
            Ok(RefinementTraceSettlement::Reproduced { .. })
        ),
        "replay does not reproduce the joint-prefix name"
    );
}

/// naming over a timed subject, fallback half: with only `send` and
/// `idle`, each is satisfiable alone but not jointly, so the least prefix with
/// no fair candidate run names `idle`; replay agrees and refuses `send`.
#[trace("TC-2536")]
#[test]
fn timed_hidden_naming_falls_back_to_the_least_unsatisfiable_prefix() {
    let world = hidden_timed_world_with(
        &[false, true],
        "ensure fair weak A::Call::send;\nensure fair weak A::Call::idle;",
        false,
        true,
    );
    let counterexample = violation(check(&world));
    assert_eq!(hidden_unfair_name(&counterexample), "idle");
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::HiddenUnfair { .. },
            ..
        }
    ));
    let send = world_constraint(&world, "send");
    let mut renamed = counterexample.fixture_copy();
    renamed.refinement = Some(RefinementFailure::HiddenUnfair { constraint: send });
    assert!(
        !matches!(
            replay_attempt(&world, &renamed),
            Ok(RefinementTraceSettlement::Reproduced { .. })
        ),
        "send is satisfiable alone, so it is not the one named"
    );
}

/// The abstract fairness constraint of `world` over operation `name`.
fn world_constraint(
    world: &Refining,
    name: &str,
) -> filament_semantic_value::fairness::FairnessConstraint {
    let [facts] = world.package.checker_record().refinement_facts() else {
        panic!("one refinement's facts");
    };
    facts
        .abstract_operation_fairness()
        .find(|constraint| constraint.operation().name() == name)
        .cloned()
        .unwrap_or_else(|| panic!("the {name} constraint"))
}

/// FR-900-AC-6: the timed abstract `send` guard holds at every instant of a
/// positive-delay concrete poll loop, so weak abstract fairness refutes it.
#[trace("TC-2539", "FR-900-AC-6")]
#[test]
fn timed_abstract_enabledness_is_read_over_the_positive_delay_loop() {
    let abstract_model = renamed_package(
        &document(&["y"], &[("send", &["inflight"])]),
        "test/timed-req",
    );
    let concrete = document(&["x"], &[("send", &["inflight"]), ("poll", &["x"])]);
    let body = refinement("self.inflight")
        .replace("late = self.late", "late = false")
        .replace("retried = self.retried", "retried = false")
        .replace(
            "step M::Call::send -> A::Call::send(self);",
            "step M::Call::send -> A::Call::send(self);\n\
             step M::Call::poll -> stutter;\n\
             ensure fair weak A::Call::send;",
        );
    let world = refining(
        &abstract_model,
        &concrete,
        &format!(
            "{DENSE}time A dense unit ms;\n{ASEND}\
             pre AClockGuard using v on A::Call::send {{ self.y >= 0 ms }}\n\
             {POLL}{body}"
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let counterexample = violation(check(&world));
    assert!(counterexample
        .prefix
        .iter()
        .filter(|step| step.transition.operation().contains("/Call/poll\""))
        .any(|step| {
            step.delay
                .as_ref()
                .is_some_and(|delay| fixture_less(&fixture_rational(0, 1), delay))
        }));
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced { .. }
    ));
}

/// FR-241-AC-4's drift under refinement: `a` (to `late`, guard `x >= 1`,
/// resets `x`) and `b` (back, guard `y > 1`, resets `y`) under `x <= 1`
/// loop with time diverging and never take `send`, yet no loop repeats
/// with equal delays, so the violating component concretises to no lasso:
/// `Undecided(LassoNotConcretized)`.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_drifting_violation_is_undecided() {
    let world = world_of(
        &["x", "y"],
        &[
            ("send", &["inflight"]),
            ("a", &["late", "x"]),
            ("b", &["late", "y"]),
        ],
        &[("send", &["inflight"])],
        DENSE,
        "pre MSend using v on M::Call::send { not self.inflight and self.retried }\n\
         post MSent using v on M::Call::send { self.inflight }\n\
         pre MA using v on M::Call::a { not self.late and self.x >= 1 ms }\n\
         post MAed using v on M::Call::a { self.late and self.x = 0 ms }\n\
         pre MB using v on M::Call::b { self.late and self.y > 1 ms }\n\
         post MBed using v on M::Call::b { not self.late and self.y = 0 ms }\n\
         time invariant HoldIdle when { not self.late } { self.x <= 1 ms }\n\
         time invariant HoldBusy when { self.late } { self.x <= 1 ms }\n",
        "step M::Call::a -> stutter;\nstep M::Call::b -> stutter;\n\
         ensure fair weak A::Call::send;",
    );
    let outcome = check(&world);
    assert!(
        matches!(
            outcome.liveness,
            Some(TimedLivenessHalf::Checked(
                TimedLivenessOutcome::Undecided {
                    cause: TimedRefinementUndecided::Zone(ZoneUndecided::LassoNotConcretized),
                    ..
                }
            ))
        ),
        "{:?}",
        outcome.liveness
    );
}

/// Under a tick source time advances by ticks: ticking forever never takes
/// `send`, which is enabled throughout, so the liveness half is violated by
/// a lasso of ticks, `Divergence`, replayed.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn a_tick_source_refutes_by_a_loop_of_ticks() {
    let world = world_of(
        &[],
        &[("send", &["inflight"]), ("tick", &[])],
        &[("send", &["inflight"])],
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M tick M::Call::tick period 1 ms unit ms;\n",
        "pre MSend using v on M::Call::send { not self.inflight and self.retried }\n\
         post MSent using v on M::Call::send { self.inflight }\n\
         pre MTick using v on M::Call::tick { not self.inflight }\n",
        "step M::Call::tick -> stutter;\nensure fair weak A::Call::send;",
    );
    let counterexample = violation(check(&world));
    let entry = counterexample.lasso.as_ref().expect("a lasso").entry;
    assert!(names(&counterexample)[entry..]
        .iter()
        .all(|name| name == "tick"));
    assert!(matches!(
        counterexample.refinement,
        Some(RefinementFailure::Divergence { .. })
    ));
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced { .. }
    ));
}

/// FR-144 over EN-6 (TC-1170): the item's value is the liveness half's
/// once the safety half is proved. With safety `Holds` and its certificate
/// accepted, the `poll` loop's violation settles the item `refuted` through
/// the lasso's replay, carrying the lasso; with the time invariant the
/// liveness half holds and the item is `Proved{Exhaustive, Uncertified}`,
/// since no core checker covers that half (ADR-020 CT-4).
#[trace("TC-1170", "FR-430-AC-5", "FR-245-AC-16")]
#[test]
fn the_item_settles_from_its_liveness_half_once_safety_is_proved() {
    use fsl_replay::{Certification, ProofBasis, TerminalValue};

    let violated = polling(false, false);
    let safety = check(&violated).safety;
    let TimedSafetyOutcome::Holds { certificate, .. } = &safety else {
        panic!("safety is proved: {safety:?}");
    };
    let (provision, abstract_package) = refinement_provisions(&violated);
    let checked = fsl_replay::check_zone_certificate(
        certificate_request(&violated, &provision, abstract_package),
        &obligation(&violated),
        &fsl_replay::read_stored_certificate(certificate, &crate::route::TestRoot::new().exec())
            .unwrap_or_else(|error| std::panic::panic_any(error)),
        fsl_replay::CertificateCheckLimits::default(),
        &mut TestRoot::new().exec(),
    );
    match checked {
        Ok(fsl_replay::ZoneCertificateVerdict::Accepted) => {}
        Err(error) => std::panic::panic_any(error),
        Ok(other) => panic!("checker accepts the liveness route's safety certificate: {other:?}"),
    }
    let record = analyzed(&violated);
    let terminal = record.terminal().expect("a terminal record");
    assert!(
        matches!((*terminal.value()).native_value(), TerminalValue::Refuted),
        "value={:?}, record={record:#?}",
        terminal.value().native_value()
    );
    let counterexample = record.counterexample().expect("the replayed lasso");
    assert_eq!(counterexample.initial_state, 0);
    assert_eq!(
        counterexample.lasso,
        Some(Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        })
    );
    let loop_steps: Vec<(bool, Option<Rational>)> = counterexample
        .prefix
        .iter()
        .map(|step| {
            (
                step.transition.operation().contains("/Call/poll\""),
                step.delay.as_ref().map(FixtureCheckedCopy::fixture_copy),
            )
        })
        .collect();
    assert_eq!(loop_steps, [(true, Some(fixture_rational(1, 1)))]);
    let [facts] = violated.package.checker_record().refinement_facts() else {
        panic!("one refinement's facts");
    };
    let constraint = facts
        .abstract_operation_fairness()
        .next()
        .expect("the ensure row")
        .clone();
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::Divergence {
            constraint: Some(constraint),
            protocol_class: None,
        })
    );

    let holds = analyzed(&polling(false, true));
    assert!(matches!(
        (*holds.terminal().expect("a terminal record").value()).native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Uncertified,
        }
    ));
}

/// FR-144's settlement of the item from both halves (TC-1170), over the
/// `poll` world's outcome with its halves replaced: an `Unsupported`
/// liveness half after a proved safety half settles V-8 with its cause
/// (ADR-020 AX-5); a safety certificate the checker rejects keeps the
/// safety half's `CertificateRejected` record whatever the liveness half
/// is, and no lasso is replayed.
#[trace("TC-1170", "FR-430-AC-5")]
#[test]
fn the_item_keeps_the_safety_record_unless_safety_is_proved() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    use fsl_replay::settle::zone_check::settle_timed_refinement;
    use fsl_replay::{
        CertificateLocus, CertificateMember, CertificateRule, InconclusiveCause, TerminalValue,
    };

    let world = polling(false, false);
    let mut outcome = check(&world);
    assert!(matches!(
        outcome.liveness,
        Some(TimedLivenessHalf::Checked(
            TimedLivenessOutcome::Violated { .. }
        ))
    ));
    let TimedSafetyOutcome::Holds { certificate, .. } = &mut outcome.safety else {
        panic!("the original safety proof holds");
    };
    certificate.initials.clear();
    let replay = crate::timed_refinement::replay_request(&world, world.abstract_initials.clone());
    let record = settle_timed_refinement(
        &outcome,
        crate::timed_refinement::settlement_request(&world, &replay),
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
        record.value().native_value()
    else {
        panic!("the safety rejection must retain its original typed locus: {record:?}");
    };
    assert_eq!(*rule, CertificateRule::Malformed);
    assert!(matches!(
        at.as_locus(),
        CertificateLocus::CertificateMember(CertificateMember::Initials)
    ));
}

/// A timed abstract `A` (clock `y`, reset by `poll`) refined by `M` (clock
/// `x`, reset by `poll`), requiring weak fairness of `A::send`, whose abstract
/// clock guard is `abstract_guard`. `M`'s `send` waits for `x >= 1`, which
/// `y >= 1` follows, so safety holds. With `hidden`, `A` also has a hidden
/// Boolean `h` (false in the one admitted initial state) that `send` needs
/// false.
fn guarded_poll(abstract_guard: &str, hidden: bool) -> Refining {
    let mut abstract_document: serde_json::Value = serde_json::from_slice(&document(
        &["y"],
        &[("send", &["inflight"]), ("poll", &["y"])],
    ))
    .expect("abstract package JSON");
    if hidden {
        abstract_document["types"][1]["fields"]
            .as_array_mut()
            .expect("abstract object fields")
            .push(crate::timed_world::wire_field(
                "h",
                "ix://filament/native/Boolean",
            ));
    }
    let abstract_document =
        renamed_package(&abstract_document.to_string().into_bytes(), "test/abstract");
    let concrete = document(&["x"], &[("send", &["inflight"]), ("poll", &["x"])]);
    let hidden_guard = if hidden { " and not self.h" } else { "" };
    let contracts = format!(
        "pre ASendable using v on A::Call::send {{ not self.inflight{hidden_guard} and {abstract_guard} }}\n\
         post ASend using v on A::Call::send {{ self.inflight }}\n\
         pre APoll using v on A::Call::poll {{ not self.inflight }}\n\
         post APolled using v on A::Call::poll {{ self.y = 0 ms }}\n\
         pre MSend using v on M::Call::send {{ not self.inflight and self.x >= 1 ms }}\n\
         post MSent using v on M::Call::send {{ self.inflight }}\n\
         pre MPoll using v on M::Call::poll {{ not self.inflight }}\n\
         post MPolled using v on M::Call::poll {{ self.x = 0 ms }}\n"
    );
    let body = refinement("self.inflight").replace(
        "step M::Call::send -> A::Call::send(self);",
        "step M::Call::send -> A::Call::send(self);\n\
         step M::Call::poll -> A::Call::poll(self);\n\
         assume fair weak M::Call::poll;\n\
         ensure fair weak A::Call::send;",
    );
    let world = refining(
        &abstract_document,
        &concrete,
        &format!("{DENSE}time A dense unit ms;\n{contracts}{body}"),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    if hidden {
        world.with_abstract_hidden_initials(&abstract_document, &[false])
    } else {
        world
    }
}

/// "Timed subjects", FR-430 "Strong fairness over time": the abstract
/// guard `y >= 1` of the weak class `send` is false just after each `poll`
/// resets `y`, so the class is not enabled at every instant of any loop and
/// its weak fairness holds; untimed enabledness would have refuted it.
#[trace("TC-2536")]
#[test]
fn an_abstract_guard_that_disables_a_weak_class_at_some_instants_holds() {
    let outcome = check(&guarded_poll("self.y >= 1 ms", false));
    assert!(
        matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }),
        "{:?}",
        outcome.safety
    );
    assert!(
        matches!(
            outcome.liveness,
            Some(TimedLivenessHalf::Checked(
                TimedLivenessOutcome::Holds { .. }
            ))
        ),
        "{:?}",
        outcome.liveness
    );
}

/// The mirror: with the guard `y >= 0` true at every instant, the `poll` loop
/// never takes the enabled class: refuted, and replay reproduces it with its
/// own reading of the abstract clocks.
#[trace("TC-2536")]
#[test]
fn an_abstract_guard_true_at_every_instant_refutes_and_replays() {
    let world = guarded_poll("self.y >= 0 ms", false);
    let counterexample = violation(check(&world));
    assert!(matches!(
        counterexample.refinement,
        Some(RefinementFailure::AbstractUnfair { .. })
    ));
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::AbstractUnfair { .. },
            ..
        }
    ));
}

/// Replay reads the abstract guard over the loop's instants too: the same
/// lasso against the world whose guard is `y >= 1` (false just after `poll`)
/// is not reproduced.
#[trace("TC-2536")]
#[test]
fn replay_does_not_reproduce_a_lasso_the_abstract_guard_disables() {
    let counterexample = violation(check(&guarded_poll("self.y >= 0 ms", false)));
    let guarded = guarded_poll("self.y >= 1 ms", false);
    assert!(
        !matches!(
            replay_attempt(&guarded, &counterexample),
            Ok(RefinementTraceSettlement::Reproduced { .. })
        ),
        "the guard disables the class at the loop's start"
    );
}

/// "Timed subjects" with a hidden abstract field: the class is read
/// per candidate from its guarded steps, so a candidate whose guard is true
/// at every instant makes the poll loop hidden-unfair, replayed.
#[trace("TC-2536")]
#[test]
fn a_timed_hidden_candidate_guard_true_at_every_instant_is_hidden_unfair() {
    let world = guarded_poll("self.y >= 0 ms", true);
    let counterexample = violation(check(&world));
    assert!(matches!(
        counterexample.refinement,
        Some(RefinementFailure::HiddenUnfair { .. })
    ));
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::HiddenUnfair { .. },
            ..
        }
    ));
}

/// The hidden mirror: a guard false at some instants of every loop leaves the
/// class not enabled throughout it, so every concrete fair loop has a fair
/// candidate run and the half holds.
#[trace("TC-2536")]
#[test]
fn a_timed_hidden_candidate_guard_that_disables_the_class_holds() {
    let outcome = check(&guarded_poll("self.y >= 1 ms", true));
    assert!(
        matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }),
        "{:?}",
        outcome.safety
    );
    assert!(
        matches!(
            outcome.liveness,
            Some(TimedLivenessHalf::Checked(
                TimedLivenessOutcome::Holds { .. }
            ))
        ),
        "{:?}",
        outcome.liveness
    );
}

/// A concrete tick source never advances the dense abstract clock; the
/// liveness half is still decided from the concrete lasso and candidate run.
#[trace("TC-2536", "FSpec-FR-740-AC-5")]
#[test]
fn a_dense_abstract_side_under_a_concrete_tick_source_decides_its_liveness_half() {
    let abstract_model = renamed_package(&document(&["y"], &[("send", &["inflight"])]), "test/req");
    let concrete = document(&[], &[("send", &["inflight"]), ("tick", &[])]);
    let body = refinement("self.inflight")
        .replace("late = self.late", "late = false")
        .replace("retried = self.retried", "retried = false")
        .replace(
            "step M::Call::send -> A::Call::send(self);",
            "step M::Call::send -> A::Call::send(self);\n\
             step M::Call::tick -> stutter;\nensure fair weak A::Call::send;",
        );
    let world = refining(
        &abstract_model,
        &concrete,
        &format!(
            "dimension Time;\nunit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\n\
             time M tick M::Call::tick period 1 ms unit ms;\n\
             time A dense unit ms;\n{ASEND}\
             pre MSend using v on M::Call::send {{ not self.inflight and self.retried }}\n\
             post MSent using v on M::Call::send {{ self.inflight }}\n\
             pre MTick using v on M::Call::tick {{ not self.inflight }}\n{body}"
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let outcome = check(&world);
    assert!(
        matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }),
        "{:?}",
        outcome.safety
    );
    assert!(
        matches!(outcome.liveness, Some(TimedLivenessHalf::Checked(_))),
        "{:?}",
        outcome.liveness
    );
}

/// FR-899 "Timed subjects": abstract `send` is enabled only at
/// `h = false` and `idle` only at `h = true`, with `ensure fair weak` for
/// each. Concrete `poll` maps to a stutter and, with `tock`, `tock` takes
/// `idle`. A loop of `tock` has the `h = true` candidate fair for both
/// constraints, and a loop of `poll` has none, so one fair loop hides the
/// other: a check of a single chosen loop of the component settles by
/// whichever it picks. `idle` modifies `h` and constrains it by no
/// postcondition, so after a `tock` the candidates are both `h` values and
/// the next concrete step of either kind still matches one. While not in
/// flight `x <= 1 ms` bounds each wait, so no behaviour idles for ever in a
/// quiescent state taking neither `tock` nor `send`: an idle tail refutes a
/// weak class it leaves enabled (`TimedSystem::is_quiescent`, and
/// `an_idle_tail_that_never_takes_an_enabled_class_refutes`). Positive-delay
/// `poll` and `tock` loops stay admitted, and after `send` the tail is fair.
fn two_loop_world(with_poll: bool) -> Refining {
    let mut abstract_document: serde_json::Value = serde_json::from_slice(&document(
        &[],
        &[("send", &["inflight"]), ("idle", &["inflight", "h"])],
    ))
    .expect("abstract package JSON");
    abstract_document["types"][1]["fields"]
        .as_array_mut()
        .expect("abstract object fields")
        .push(crate::timed_world::wire_field(
            "h",
            "ix://filament/native/Boolean",
        ));
    let abstract_document =
        renamed_package(&abstract_document.to_string().into_bytes(), "test/req");
    let operations: &[(&str, &[&str])] = if with_poll {
        &[("send", &["inflight"]), ("poll", &["x"]), ("tock", &["x"])]
    } else {
        &[("send", &["inflight"]), ("tock", &["x"])]
    };
    let concrete = document(&["x"], operations);
    let poll_row = if with_poll {
        "step M::Call::poll -> stutter;\n"
    } else {
        ""
    };
    let poll_contracts = if with_poll {
        "pre MPoll using v on M::Call::poll { not self.inflight }\n\
         post MPolled using v on M::Call::poll { self.x = 0 ms }\n"
    } else {
        ""
    };
    let contracts = format!(
        "pre ASendable using v on A::Call::send {{ not self.inflight and not self.h }}\n\
         post ASend using v on A::Call::send {{ self.inflight }}\n\
         pre AIdleable using v on A::Call::idle {{ self.h }}\n\
         post AIdled using v on A::Call::idle {{ self.inflight = pre(self.inflight) }}\n\
         pre MSend using v on M::Call::send {{ not self.inflight }}\n\
         post MSent using v on M::Call::send {{ self.inflight }}\n\
         {poll_contracts}\
         pre MTock using v on M::Call::tock {{ not self.inflight }}\n\
         post MTocked using v on M::Call::tock {{ self.x = 0 ms }}\n"
    );
    let progress = "time invariant Progress when { not self.inflight } { self.x <= 1 ms }\n";
    let body = refinement("self.inflight").replace(
        "step M::Call::send -> A::Call::send(self);",
        &format!(
            "step M::Call::send -> A::Call::send(self);\n{poll_row}\
             step M::Call::tock -> A::Call::idle(self);\n\
             ensure fair weak A::Call::send;\nensure fair weak A::Call::idle;"
        ),
    );
    refining(
        &abstract_document,
        &concrete,
        &format!("{DENSE}{contracts}{progress}{body}"),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"))
    .with_abstract_hidden_initials(&abstract_document, &[false, true])
}

/// "Timed subjects": the `poll` loop is fair to no candidate and
/// is found although a `tock` loop of the same component has a fair candidate
/// run; the half is violated, never undecided, and the lasso replays.
#[trace("TC-2536")]
#[test]
fn a_fair_loop_of_a_timed_component_does_not_hide_an_unfair_one() {
    let world = two_loop_world(true);
    let counterexample = violation(check(&world));
    assert!(names(&counterexample).iter().all(|name| name == "poll"));
    // FR-241: a non-terminal loop elapses positive total time. `x <= 1 ms`
    // bounds each wait, not the loop, and the zone representative is free.
    let lasso = counterexample.lasso.as_ref().expect("a lasso");
    assert!(!lasso.terminal_stutter, "{lasso:?}");
    let loop_steps = &counterexample.prefix[lasso.entry..];
    assert!(!loop_steps.is_empty());
    let one = fixture_rational(1, 1);
    let mut total = fixture_rational(0, 1);
    for step in loop_steps {
        if let Some(delay) = &step.delay {
            assert!(!fixture_less(&one, delay), "{delay:?}");
            total = fixture_add(&total, delay);
        }
    }
    assert!(fixture_less(&fixture_rational(0, 1), &total), "{total:?}");
    assert_eq!(hidden_unfair_name(&counterexample), "idle");
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::HiddenUnfair { .. },
            ..
        }
    ));
}

/// "Timed subjects": with only the `tock` loop, every concrete fair loop has the
/// `h = true` candidate fair for both constraints, so the half holds over a
/// component of several loops.
#[trace("TC-2536")]
#[test]
fn every_loop_of_a_timed_component_with_a_fair_candidate_run_holds() {
    let outcome = check(&two_loop_world(false));
    assert!(matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }));
    assert!(
        matches!(
            outcome.liveness,
            Some(TimedLivenessHalf::Checked(
                TimedLivenessOutcome::Holds { .. }
            ))
        ),
        "{:?}",
        outcome.liveness
    );
}

/// "Timed subjects": the walk-summary search is charged against
/// `max_symbolic_transitions`, which the safety half and the whole liveness
/// product share. A limit that admits both but not the search stops the
/// half in the search: the stopped counts are the unbudgeted product's, so
/// the product was complete, and the half never holds.
#[trace("TC-2536")]
#[test]
fn the_exact_loop_search_stops_at_its_budget_and_never_holds() {
    let world = two_loop_world(false);
    let unbudgeted = check(&world);
    let TimedSafetyOutcome::Holds { stats: safety, .. } = unbudgeted.safety else {
        panic!("safety holds: {:?}", unbudgeted.safety);
    };
    let Some(TimedLivenessHalf::Checked(TimedLivenessOutcome::Holds { stats: product })) =
        unbudgeted.liveness
    else {
        panic!("the unbudgeted half holds: {:?}", unbudgeted.liveness);
    };
    let admitted = safety.retained_edges + product.retained_edges;
    let stopped =
        (0..=64).find_map(|spare| {
            let mut request = safety_request(&world);
            request.limits.max_symbolic_transitions = admitted + spare;
            let outcome = check_timed_refinement(request, &mut TestRoot::new().exec())
                .unwrap_or_else(|error| std::panic::panic_any(error));
            match outcome.liveness {
                Some(TimedLivenessHalf::Checked(TimedLivenessOutcome::Stopped {
                    stats, ..
                })) if stats.retained_edges == product.retained_edges => Some(stats),
                _ => None,
            }
        });
    let stats = stopped.expect("some limit stops the search after the product is complete");
    assert_eq!(stats.symbolic_states, product.symbolic_states);
    assert_eq!(stats.zone_bytes, product.zone_bytes);
}
