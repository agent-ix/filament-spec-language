// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-237 (TC-692, TC-710): the replay of a counterexample over a timed
//! subject, through `replay_timed_counterexample`, and FR-235 (TC-690,
//! TC-710): the settlement of EN-6's outcome as one terminal record, over
//! the timed fixtures of `crate::zone_search`.
//!
//! The replay is driven directly over the test world's timed subject. The
//! end-to-end path through `replay_model_trace`, which recompiles the unit,
//! waits for S4 to write a timed model's members (FR-230, QSL-580).

use filament_exact::{Cancel, Rational, Undefined};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::fairness::FairnessKind;
use fsl_analyze::zone_check::{ZoneCheckLimits, ZoneCheckOutcome, ZoneStats};
use fsl_eval::simulation::model::{TimedState, TimedSystem};
use fsl_eval::simulation::ExplorationLimits;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::diagnostic::Code;
use fsl_replay::settle::zone_check::{settle_zone_check, ZoneCheckRecord, ZoneItem};
use fsl_replay::{
    CertificateLocus, CertificateRule, ClosedFormAnalysis, ClosureRule, ClosureStutter,
    CounterexampleKind, DelayBar, DisagreementCause, IncompleteCause, InconclusiveCause, Lasso,
    ModelCheckLimit, ModelStep, ModelTraceObservation, ModelTraceRefusal, ModelTraceValue,
    ProofBasis, ReplayRefusal, ResultLabel, SettlementBasis, StepSite, TemporalCounterexample,
    TerminalValue, UnavailabilityCause,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_semantics::family::UnsupportedItem;
use ix_trace_rs::trace;

use crate::timed_world::{document, world, World, DENSE};
use crate::zone_search::{
    claim, delays, lock, operations, retried_at, rpc, rpc_variant, short_of_data_claim, stall,
    stall_resetting, ticker, time_lock_item, violated, windowed, Outcome, INFINITE, TIMED,
};
use crate::zone_support::exact;

#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/zone_replay_fixtures.rs"]
mod zone_replay_fixtures;
pub(crate) use zone_replay_fixtures::{
    payload, reproduced, settlement_request, walk, walk_result, whole,
};

fn preserve_replay_stop<T>(result: Result<T, ReplayRefusal>) -> Result<T, ReplayRefusal> {
    match result {
        Err(ReplayRefusal::Stopped(stop)) => std::panic::panic_any(stop),
        other => other,
    }
}

pub(crate) fn replay_on(
    world: &World,
    payload: &TemporalCounterexample,
    derived: bool,
    exploration: &ExplorationLimits,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    preserve_replay_stop(zone_replay_fixtures::replay_on(
        world,
        payload,
        derived,
        exploration,
    ))
}

pub(crate) fn replay_with_hints(
    world: &World,
    payload: &TemporalCounterexample,
    derived: bool,
    exploration: &ExplorationLimits,
) -> Result<(ModelTraceObservation, Vec<fsl_replay::StrongFairnessHint>), ReplayRefusal> {
    preserve_replay_stop(zone_replay_fixtures::replay_with_hints(
        world,
        payload,
        derived,
        exploration,
    ))
}

pub(crate) fn replay(
    world: &World,
    payload: &TemporalCounterexample,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    preserve_replay_stop(zone_replay_fixtures::replay(world, payload))
}

#[path = "zone_replay/replay_boundary_cases.rs"]
mod replay_boundary_cases;

fn assert_reproduced(actual: &ModelTraceObservation, expected: &ModelTraceObservation) {
    let (
        ModelTraceObservation::Reproduced {
            value,
            trace_position,
        },
        ModelTraceObservation::Reproduced {
            value: expected_value,
            trace_position: expected_position,
        },
    ) = (actual, expected)
    else {
        panic!("both original replay controls must reproduce: {actual:?}, {expected:?}");
    };
    assert_eq!(value, expected_value);
    assert_eq!(trace_position, expected_position);
}

fn parity(settlement: &ModelTraceObservation) -> bool {
    matches!(settlement, ModelTraceObservation::Inconclusive(_))
}

fn refusal(result: Result<ModelTraceObservation, ReplayRefusal>) -> (ModelTraceRefusal, Code) {
    match result {
        Err(ReplayRefusal::Stopped(stop)) => std::panic::panic_any(stop),
        Err(ReplayRefusal::ModelTrace(refusal)) => {
            let code = refusal.code();
            (*refusal, code)
        }
        other => panic!("expected a model-trace refusal, got {other:?}"),
    }
}

/// Part of FR-237-AC-1 (TC-692): FR-236-AC-1's counterexample, `send` at
/// 0, `timeout` after 3 and `reply` after 0 over `Rpc` with `T = 3 ms`,
/// replays to `reproduced-with-evaluated-witness` at trace position 3: the
/// delay 3 is admissible under `x <= 3` and `x <= T`, and the guards
/// `x >= 3` and `x >= 1` hold after it. The `Settles` half is
/// `crate::zone_mitl::settles_is_proved_and_its_strict_variant_refuted`.
#[trace("TC-692")]
#[test]
fn a_late_reply_replays_with_its_delays() {
    let three = rpc(3);
    let counterexample = violated(claim(&three, ZoneCheckLimits::default(), &Cancel::new()));
    assert_eq!(operations(&counterexample), ["send", "timeout", "reply"]);
    assert_eq!(delays(&counterexample), [whole(0), whole(3), whole(0)]);
    let settlement = replay(&three, &counterexample).expect("replays");
    assert_reproduced(
        &(settlement),
        &(ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: Some(3),
        }),
    );
}

/// FR-237-AC-2: refusals settle no result. The `timeout` delay 5/2 leaves
/// its guard `x >= 3` false, named by its clause `Timeout`; 7/2 passes
/// `x <= 3`, named by the invariant `ServerDeadline`; an altered post-state
/// state key selects no successor (`stale_dependency`); a lasso whose loop
/// takes no time, and one whose loop does not return to its entry's clock
/// values, are refused.
#[trace("TC-692", "FR-237-AC-2")]
#[test]
fn a_counterexample_that_breaks_time_is_refused() {
    let three = rpc(3);
    let counterexample = violated(claim(&three, ZoneCheckLimits::default(), &Cancel::new()));
    let mut early = counterexample.fixture_copy();
    early.prefix[1].delay = Some(exact(5, 2));
    let (cause, code) = refusal(replay(&three, &early));
    assert!(
        matches!(
            &cause,
            ModelTraceRefusal::GuardFails { step: 1, guards, .. } if guards == &["Timeout"]
        ),
        "{cause:?}"
    );
    assert_eq!(code, Code::InvalidRuntimeInput);
    let mut late = counterexample.fixture_copy();
    late.prefix[1].delay = Some(exact(7, 2));
    let (cause, code) = refusal(replay(&three, &late));
    assert_eq!(
        cause,
        ModelTraceRefusal::DelayNotAdmissible {
            step: Some(1),
            delay: exact(7, 2),
            bar: DelayBar::TimeInvariant("ServerDeadline".to_owned()),
        }
    );
    assert_eq!(code, Code::InvalidRuntimeInput);
    let mut altered = counterexample;
    altered.prefix[2].post_state = altered.prefix[0].post_state.clone();
    let (cause, code) = refusal(replay(&three, &altered));
    assert!(
        matches!(cause, ModelTraceRefusal::PostState { step: 2, .. }),
        "{cause:?}"
    );
    assert_eq!(code, Code::StaleDependency);

    // `Lock`: `go` to B, then `ping`, which changes no field and resets no
    // clock, as the loop.
    let world = lock();
    let loop_of = |delay: Rational| {
        payload(
            &world,
            walk(&world, &[("go", whole(0)), ("ping", delay)]),
            CounterexampleKind::Formula,
            Some(Lasso {
                entry: 1,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            }),
        )
    };
    let (cause, code) = refusal(replay(&world, &loop_of(whole(0))));
    assert_eq!(cause, ModelTraceRefusal::LoopZeroDelay { entry: 1 });
    assert_eq!(code, Code::InvalidRuntimeInput);
    let (cause, _) = refusal(replay(&world, &loop_of(exact(1, 2))));
    assert_eq!(cause, ModelTraceRefusal::LoopOpen { entry: 1, steps: 2 });
}

/// FR-128-AC-11: the timed alphabet has no closure step, so a listed one
/// refuses at its `/transition/type` through the timed entry before any step
/// is re-executed: the same payload without it refuses on its zero-delay
/// loop, which the alphabet check precedes.
#[trace("TC-523", "FR-128-AC-11")]
#[test]
fn a_timed_subject_refuses_a_closure_step_before_executing_the_loop() {
    let world = lock();
    let mut counterexample = payload(
        &world,
        walk(&world, &[("go", whole(0)), ("ping", whole(0))]),
        CounterexampleKind::Formula,
        Some(Lasso {
            entry: 1,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        }),
    );
    let (cause, _) = refusal(replay(&world, &counterexample));
    assert_eq!(cause, ModelTraceRefusal::LoopZeroDelay { entry: 1 });
    counterexample.closure_stutters = vec![ClosureStutter {
        site: StepSite::Loop(0),
        post_state: counterexample.prefix[0].post_state.clone(),
        delay: None,
    }];
    let (cause, code) = refusal(replay(&world, &counterexample));
    assert_eq!(
        cause,
        ModelTraceRefusal::ClosureStutter {
            pointer: "/loop/0/transition/type".to_owned(),
            rule: ClosureRule::Alphabet,
        }
    );
    assert_eq!(code, Code::InvalidRuntimeInput);
}

/// FR-128-AC-11: the request-side flag does not admit a closure step into the
/// timed alphabet. Through `replay_model_trace`, whose subject names the timed
/// reading, the flag selected and unselected both refuse a listed closure step
/// at its `/transition/type` before any step runs.
#[trace("TC-523", "FR-128-AC-11")]
#[test]
fn a_timed_request_selecting_the_flag_still_refuses_a_closure_step() {
    let world = lock();
    let mut counterexample = payload(
        &world,
        walk(&world, &[("go", whole(0)), ("ping", whole(0))]),
        CounterexampleKind::Formula,
        Some(Lasso {
            entry: 1,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        }),
    );
    counterexample.closure_stutters = vec![ClosureStutter {
        site: StepSite::Loop(0),
        post_state: counterexample.prefix[0].post_state.clone(),
        delay: None,
    }];
    let node = &world.package.checked().temporal_clauses()[0];
    let request = world.request();
    for selected in [false, true] {
        let bounds = fixture_bounds();
        let storage = fixture_storage();
        let envelope_node = fsl_foundation::node_wire::node_key_from_view(
            node.identity().view(),
            &bounds,
            &storage,
        )
        .unwrap_or_else(|stop| {
            eprintln!("envelope node identity fixture copy stopped: {stop:?}");
            std::panic::panic_any(stop)
        });
        let occurrence_node = fsl_foundation::node_wire::node_key_from_view(
            node.identity().view(),
            &bounds,
            &storage,
        )
        .unwrap_or_else(|stop| {
            eprintln!("occurrence node identity fixture copy stopped: {stop:?}");
            std::panic::panic_any(stop)
        });
        let role = filament_exact::Role::construct(
            node.claim().role().as_str().to_owned(),
            &bounds,
            &storage,
        )
        .unwrap_or_else(|stop| {
            eprintln!("fixture claim role construction stopped: {stop:?}");
            std::panic::panic_any(stop)
        });
        let origin =
            filament_exact::Origin::construct(role, node.claim().ordinal(), &bounds, &storage)
                .unwrap_or_else(|stop| {
                    eprintln!("fixture claim origin construction stopped: {stop:?}");
                    std::panic::panic_any(stop)
                });
        let refused = crate::model_intake_support::replay_model_trace(
            crate::model_settle_support::request(
                &world.package,
                &[],
                &world.documents.document,
                world.documents.snapshots.iter(),
                &world.extra.unit,
            ),
            &fsl_replay::ModelTraceSubject {
                timed: Some(fsl_replay::TimedReplay {
                    model: "M".to_owned(),
                    exploration: ExplorationLimits::default(),
                    max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
                    digital: false,
                }),
                initial: request.initial.clone(),
                universes: request.universes.clone(),
                expansion: request.limits.expansion,
                stutter_closure: selected,
            },
            &crate::model_settle_support::envelope_at(
                counterexample.fixture_copy(),
                envelope_node,
                fsl_replay::OccurrenceKey::new(occurrence_node, origin),
            ),
            None,
            fsl_replay::ReplayLimits::default(),
            &filament_exact::Cancel::new(),
        );
        let (cause, code) = refusal(refused.map(|result| result.into_observations().0));
        assert_eq!(
            cause,
            ModelTraceRefusal::ClosureStutter {
                pointer: "/loop/0/transition/type".to_owned(),
                rule: ClosureRule::Alphabet,
            },
            "selected {selected}"
        );
        assert_eq!(code, Code::InvalidRuntimeInput);
    }
}

/// The strict-guard `Rpc` (ADR-026 §11): `reply` needs `x > 3 ms`,
/// `timeout` `x > T`, `T = 3 ms`.
fn strict(reply: &str) -> World {
    rpc_variant(
        3,
        reply,
        ">",
        INFINITE,
        "temporal NoLateReply using inf over (c: M::Call) clock \"model-steps\" on origin \
         { always holds(not c.late) }\n",
    )
}

/// The strict-guard variant's time-lock counterexample (FR-236-AC-2):
/// `send` after 0, `final_delay` 3.
fn time_lock(world: &World) -> TemporalCounterexample {
    TemporalCounterexample {
        over_binding: None,
        fairness: Vec::new(),
        final_delay: Some(whole(3)),
        closure_stutters: Vec::new(),
        ..payload(
            world,
            walk(world, &[("send", whole(0))]),
            CounterexampleKind::TimeLock,
            None,
        )
    }
}

/// FR-237-AC-3: the strict-guard variant's local time-lock reproduces: at
/// `x = 3` no delay is admissible and neither `reply` nor `timeout` is
/// enabled. Replayed against the variant with `reply` guarded by `x >= 3
/// ms`, `reply` is enabled there, so replay takes the non-local arm, whose
/// exploration reaches the quiescent `Replied` state: `inconclusive`.
#[trace("TC-692", "FR-237-AC-3")]
#[test]
fn a_local_time_lock_reproduces_and_a_live_one_does_not() {
    let locked = strict("> 3");
    let settlement = replay_on(
        &locked,
        &time_lock(&locked),
        true,
        &ExplorationLimits::default(),
    )
    .expect("replays");
    assert_reproduced(
        &(settlement),
        &(ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: None,
        }),
    );
    let live = strict(">= 3");
    let settlement = replay_on(
        &live,
        &time_lock(&live),
        true,
        &ExplorationLimits::default(),
    )
    .expect("replays");
    assert!(parity(&settlement), "{settlement:?}");
}

/// FR-237-AC-5 (TC-710): FR-239-AC-5's counterexample over `Ticker`
/// replays to `reproduced-with-evaluated-witness`, the undefined evaluation
/// at position 2, time stamp 2; with its last step removed it settles
/// `inconclusive`.
#[trace("TC-710", "FR-237-AC-5")]
#[test]
fn an_undefined_evaluation_replays_at_its_time() {
    let world = ticker(false);
    let counterexample = violated(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    let settlement = replay(&world, &counterexample).expect("replays");
    let ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Undefined(undefined),
        trace_position,
    } = &settlement
    else {
        panic!("expected a reproduction, got {settlement:?}");
    };
    assert_eq!(*trace_position, Some(2));
    assert_eq!(undefined.site.position, 2);
    assert_eq!(
        undefined
            .site
            .time
            .as_ref()
            .map(|time| time.stamp.fixture_copy()),
        Some(whole(2))
    );
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    let mut short = counterexample;
    short.prefix.pop();
    let settlement = replay(&world, &short).expect("replays");
    assert!(parity(&settlement), "{settlement:?}");
}

/// `Stall`'s non-local time-lock counterexample with `final_delay`
/// `delay`: an empty stem.
fn stalled(world: &World, delay: Rational) -> TemporalCounterexample {
    TemporalCounterexample {
        over_binding: None,
        fairness: Vec::new(),
        final_delay: Some(delay),
        closure_stutters: Vec::new(),
        ..payload(world, Vec::new(), CounterexampleKind::TimeLock, None)
    }
}

/// Part of FR-237-AC-4 (TC-692): the `Stall` model's non-local time-lock
/// counterexample (stem empty, `final_delay` 1/2) reproduces by fresh
/// exploration finding no quiescent state and no cycle with positive
/// delay; against the variant with `ping` resetting `x` it settles
/// `inconclusive`, `ReplayParity`; an exploration limit stops it (V-7).
/// With `final_delay` 1 the last state `x = 1` admits no positive delay
/// while `ping` is enabled, so it takes the non-local arm and reproduces.
/// EN-6's own `Stall` counterexample (FR-240), whose final delay is the
/// least one, 0 by FR-241, reproduces and settles `refuted`,
/// `closed-scope`. Replaying one envelope twice gives equal results. Not
/// covered: a limit of one state, which `Stall`'s closure, one symbolic
/// state with `ping` looping on it, never exceeds; the transition limit
/// stops it instead (spec gap STD-493).
#[trace("TC-692")]
#[test]
fn a_non_local_time_lock_reproduces_by_fresh_exploration() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let world = stall();
    let reproduced_lock = ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Truth(false),
        trace_position: None,
    };
    let half = stalled(&world, exact(1, 2));
    let settlement =
        replay_on(&world, &half, true, &ExplorationLimits::default()).expect("replays");
    assert_reproduced(&settlement, &reproduced_lock);
    assert_reproduced(
        &replay_on(&world, &half, true, &ExplorationLimits::default()).expect("replays"),
        &settlement,
    );

    let resetting = stall_resetting();
    let settlement = replay_on(
        &resetting,
        &stalled(&resetting, exact(1, 2)),
        true,
        &ExplorationLimits::default(),
    )
    .expect("replays");
    assert!(parity(&settlement), "{settlement:?}");
    let record = settle_zone_check(
        ZoneItem::Outcome(&ZoneCheckOutcome::Violated {
            counterexample: Box::new(half.fixture_copy()),
            stats: ZoneStats::default(),
            non_zeno: None,
        }),
        settlement_request(
            &resetting,
            fsl_replay::CertifiedItem::TimeLockFreedom,
            Default::default(),
            ExplorationLimits::default(),
        ),
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the independent replay runs over the selected resetting subject");
    assert!(
        matches!(
            record.value().native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
        ),
        "{record:?}"
    );

    let one = ExplorationLimits {
        max_states: 1,
        ..ExplorationLimits::default()
    };
    assert_reproduced(
        &replay_on(&world, &half, true, &one).expect("replays"),
        &reproduced_lock,
    );
    let none = ExplorationLimits {
        max_transitions: 0,
        ..ExplorationLimits::default()
    };
    let settlement = replay_on(&world, &half, true, &none).expect("replays");
    assert!(
        matches!(
            &settlement,
            ModelTraceObservation::Stopped {
                stop,
                ..
            }
        if stop.setting == Some(ModelCheckLimit::MaxTransitions.setting()) && stop.bound == Some(0)),
        "{settlement:?}"
    );
    let record = settle_zone_check(
        ZoneItem::Outcome(&ZoneCheckOutcome::Violated {
            counterexample: Box::new(half),
            stats: ZoneStats::default(),
            non_zeno: None,
        }),
        settlement_request(
            &world,
            fsl_replay::CertifiedItem::TimeLockFreedom,
            Default::default(),
            none,
        ),
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the independent replay retains its original exploration ceiling");
    assert!(record.value().incomplete_cause().is_some(), "{record:?}");

    let at_bound = stalled(&world, exact(1, 1));
    assert_reproduced(
        &replay_on(&world, &at_bound, true, &ExplorationLimits::default()).expect("replays"),
        &reproduced_lock,
    );

    let outcome = time_lock_item(&world);
    let ZoneCheckOutcome::Violated {
        counterexample: found,
        ..
    } = &outcome
    else {
        panic!("the original time-lock outcome is violated");
    };
    assert_eq!(found.as_ref(), &stalled(&world, exact(0, 1)));
    let record = settle_zone_check(
        ZoneItem::Outcome(&outcome),
        settlement_request(
            &world,
            fsl_replay::CertifiedItem::TimeLockFreedom,
            Default::default(),
            ExplorationLimits::default(),
        ),
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.basis(), SettlementBasis::ClosedScope);
}

/// `Lock` with `ping` resetting `x` when `resets`.
pub(crate) fn lock_resetting(resets: bool) -> World {
    if !resets {
        return lock();
    }
    world(
        &document(&["x"], &[("go", &["phase"]), ("ping", &["x"])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
             pre Ping using v on M::Call::ping {{ self.phase = 1 }}\n\
             post Pinged using v on M::Call::ping {{ self.x = 0 ms }}\n\
             time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
             temporal StaysA using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(c.phase = 0) }}\n"
        ),
    )
}

/// FR-237-AC-6 (and FR-1051-AC-16, route R-52): over `Lock`, the claim
/// `always holds(c.phase = A)` is true when `ping` resets nothing. Hand
/// derivation: `go` is the only step out of phase `A` and leads to phase `B`,
/// where the invariant `x <= 1` holds and no step resets `x` (`ping` changes
/// nothing), so from `B` time can pass for 1 ms at most; a run that enters
/// `B` is not time-divergent and is no behaviour of the model, while every
/// time-divergent run stays in `A` forever. So the claim holds, and the
/// counterexample `go` after delay 0 is forged for a true claim: it settles
/// `inconclusive` with the disagreement `Verdicts`: the replayed state
/// `(B, x = 0)` has no time-divergent continuation, since `x <= 1` holds
/// in B and `ping` resets nothing. Where `ping` resets `x` the same
/// counterexample reproduces; with an exploration limit of one state the
/// replay stops (V-7).
#[trace("TC-692", "FR-237-AC-6")]
#[test]
fn a_violation_on_time_locked_behaviour_does_not_reproduce() {
    for resets in [false, true] {
        let world = lock_resetting(resets);
        let counterexample = payload(
            &world,
            walk(&world, &[("go", whole(0))]),
            CounterexampleKind::Formula,
            None,
        );
        let settlement = replay(&world, &counterexample).expect("replays");
        if resets {
            assert!(reproduced(&settlement), "{settlement:?}");
            let stopped = replay_on(
                &world,
                &counterexample,
                false,
                &ExplorationLimits {
                    max_states: 1,
                    max_transitions: 100,
                },
            )
            .expect("replays");
            assert!(
                matches!(
                    &stopped,
                    ModelTraceObservation::Stopped { stop, .. }
                        if stop.setting == Some(ModelCheckLimit::MaxStates.setting()) && stop.bound == Some(1)
                ),
                "{stopped:?}"
            );
        } else {
            let ModelTraceObservation::Inconclusive(cause) = &settlement else {
                panic!("the forged violation is not reproduced: {settlement:?}");
            };
            assert!(
                matches!(cause, DisagreementCause::Verdicts { .. }),
                "{cause:?}"
            );
        }
    }
}

/// A non-proof outcome never asks for proof provision.
fn settle(
    world: &World,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    outcome: &Outcome,
    result: Result<fsl_replay::TraceReplayData<'_>, ReplayRefusal>,
) -> ZoneCheckRecord {
    let cancel = Cancel::new();
    let item = match outcome {
        ZoneCheckOutcome::Violated { counterexample, .. } => match &counterexample.kind {
            CounterexampleKind::Deadlock => fsl_replay::CertifiedItem::DeadlockFreedom,
            CounterexampleKind::TimeLock => fsl_replay::CertifiedItem::TimeLockFreedom,
            _ => fsl_replay::CertifiedItem::Clause {
                claim: crate::zone_search::claim_occurrence(world),
            },
        },
        _ => fsl_replay::CertifiedItem::Clause {
            claim: crate::zone_search::claim_occurrence(world),
        },
    };
    let mut request = settlement_request(
        world,
        item,
        Default::default(),
        ExplorationLimits::default(),
    );
    request.replay = result;
    settle_zone_check(
        ZoneItem::Outcome(outcome),
        request,
        output_owner,
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the fixture native construction succeeds")
}

/// FR-235-AC-1 (TC-690): each row of FR-235's map, from its input to its
/// terminal value, FR-360 label, FR-243 basis and O-16 category; and the
/// zone-certified, closed-form and bounded-solver bases each settle as
/// success.
#[trace("TC-690", "FR-235-AC-1")]
#[test]
fn each_timed_verdict_row_settles_as_stated() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let four = rpc(4);
    let proof = claim(&four, ZoneCheckLimits::default(), &Cancel::new());
    let mut settle_proof = |outcome: &Outcome, limits| {
        settle_zone_check(
            ZoneItem::Outcome(outcome),
            settlement_request(
                &four,
                fsl_replay::CertifiedItem::Clause {
                    claim: crate::zone_search::claim_occurrence(&four),
                },
                limits,
                ExplorationLimits::default(),
            ),
            &mut output_admission,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("zone proof settlement")
    };
    // V-1.
    let record = settle_proof(&proof, Default::default());
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::ZoneCertified,
            certification: fsl_replay::Certification::Certified,
        }
    ));
    assert_eq!(
        (record.label(), record.basis(), record.value().category()),
        (
            ResultLabel::Proved,
            SettlementBasis::ClosedScope,
            Category::Success
        )
    );
    assert_eq!(record.method(), "zone-certified");
    // V-6, a rejected certificate.
    let ZoneCheckOutcome::Holds { certificate, stats } = &proof else {
        panic!("expected a safety proof");
    };
    let mut certificate = crate::timed_zone_checker::copy_certificate(certificate);
    certificate.initials.clear();
    let missing_initials = ZoneCheckOutcome::Holds {
        certificate: Box::new(certificate),
        stats: *stats,
    };
    let record = settle_proof(&missing_initials, Default::default());
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
        rule: actual_rule,
        at,
    }) = record.value().native_value()
    else {
        panic!("the original certificate rejection is retained");
    };
    assert_eq!(*actual_rule, CertificateRule::Malformed);
    assert!(matches!(
        at.as_locus(),
        CertificateLocus::CertificateMember(fsl_replay::CertificateMember::Initials)
    ));
    assert_eq!(
        (record.label(), record.basis(), record.value().category()),
        (
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Category::Inconclusive
        )
    );
    // V-7, a stopped check.
    let record = settle_proof(
        &proof,
        fsl_replay::CertificateCheckLimits {
            max_certificate_edges: 1,
            ..Default::default()
        },
    );
    assert!(matches!(
        record.value().incomplete_cause(),
        Some(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::CertificateMaxEdges.setting())
                && stop.bound == Some(1)
    ));
    assert_eq!(record.value().category(), Category::Incomplete);

    // V-4: a reproduced formula counterexample.
    let three = rpc(3);
    let refuted = claim(&three, ZoneCheckLimits::default(), &Cancel::new());
    let record = settle_zone_check(
        ZoneItem::Outcome(&refuted),
        settlement_request(
            &three,
            fsl_replay::CertifiedItem::Clause {
                claim: crate::zone_search::claim_occurrence(&three),
            },
            Default::default(),
            ExplorationLimits::default(),
        ),
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the independent checker reproduces the formula counterexample");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(
        (record.label(), record.basis(), record.value().category()),
        (
            ResultLabel::Refuted,
            SettlementBasis::DecisiveCounterexample,
            Category::Violation
        )
    );
    assert!(record.counterexample().is_some());
    // V-6's pure observation rows are checked inside the settlement owner.
    let refused =
        ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::LoopZeroDelay { entry: 0 }));
    let record = settle(&three, &mut output_admission, &refuted, Err(refused));
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::InvalidRuntimeInput))
    ));
    assert!(record.counterexample().is_none());
    // A cancelled run.
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancel);
    let cancelled = claim(&four, ZoneCheckLimits::default(), fixture.bounds().cancel());
    let record = settle_zone_check(
        ZoneItem::Outcome(&cancelled),
        settlement_request(
            &four,
            fsl_replay::CertifiedItem::Clause {
                claim: crate::zone_search::claim_occurrence(&four),
            },
            Default::default(),
            ExplorationLimits::default(),
        ),
        &mut output_admission,
        &mut fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage()),
    )
    .expect("a stopped run settles");
    assert!(
        matches!(
            record.value().incomplete_cause(),
            Some(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ),
        "{:?}",
        record.value()
    );
    assert_eq!(record.value().category(), Category::Incomplete);

    // The success bases.
    for basis in [
        ProofBasis::ZoneCertified,
        ProofBasis::ClosedForm {
            analysis: ClosedFormAnalysis::FixedPriorityRta,
        },
        ProofBasis::BoundedSolver {
            method: fsl_replay::SolverMethod::DeltaComplete,
            horizon: fsl_replay::SolverHorizon::new(
                whole(1),
                &fixture_bounds(),
                &fixture_storage(),
            )
            .expect("a horizon"),
            jumps: 1,
            exhaustive: std::collections::BTreeSet::new(),
        },
    ] {
        let value = TerminalValue::Proved {
            basis,
            certification: fsl_replay::Certification::Certified,
        };
        assert_eq!(value.category(), Category::Success);
    }
}

pub(crate) fn fault() -> ReplayRefusal {
    ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
        "test",
        "not-called",
    ))
}

/// FR-235-AC-3 (TC-690): `NoLateReply` with `T = 3 ms` settles `refuted`
/// only after FR-237's replay reproduces it; with the `timeout` delay
/// changed to 5/2 the replay refuses and the item settles `inconclusive`.
/// The strict-guard variant's time-lock-freedom item, with the time-lock
/// counterexample, settles `refuted`, basis `closed-scope`, kind
/// `TimeLock`.
#[trace("TC-690", "FR-235-AC-3")]
#[test]
fn a_timed_refutation_settles_through_its_replay() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let three = rpc(3);
    let refuted = claim(&three, ZoneCheckLimits::default(), &Cancel::new());
    let mut settle_with = |outcome: &Outcome| {
        settle_zone_check(
            ZoneItem::Outcome(outcome),
            settlement_request(
                &three,
                fsl_replay::CertifiedItem::Clause {
                    claim: crate::zone_search::claim_occurrence(&three),
                },
                Default::default(),
                ExplorationLimits::default(),
            ),
            &mut output_admission,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    };
    let record = settle_with(&refuted);
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
    let ZoneCheckOutcome::Violated {
        counterexample,
        stats,
        ..
    } = &refuted
    else {
        panic!("a violation");
    };
    let mut early = counterexample.as_ref().fixture_copy();
    early.prefix[1].delay = Some(exact(5, 2));
    let tampered = ZoneCheckOutcome::Violated {
        counterexample: Box::new(early),
        stats: *stats,
        non_zeno: None,
    };
    let record = settle_with(&tampered);
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::InvalidRuntimeInput))
    ));
    assert_eq!(record.label(), ResultLabel::Inconclusive);

    let locked = strict("> 3");
    let outcome = time_lock_item(&locked);
    let ZoneCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("the original time-lock outcome is violated");
    };
    assert_eq!(counterexample.as_ref(), &time_lock(&locked));
    let record = settle_zone_check(
        ZoneItem::Outcome(&outcome),
        settlement_request(
            &locked,
            fsl_replay::CertifiedItem::TimeLockFreedom,
            Default::default(),
            ExplorationLimits::default(),
        ),
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.basis(), SettlementBasis::ClosedScope);
    assert_eq!(
        record
            .into_counterexample()
            .map(|counterexample| counterexample.kind),
        Some(CounterexampleKind::TimeLock)
    );
}

/// FR-235-AC-4 (TC-690): FR-232-AC-3's `Stall` claim settles
/// `inconclusive`, `NoAdmittedBehaviour`; FR-234-AC-3's punctual liveness
/// claim settles `unsupported`, `PunctualInterval`; a zone search stopped
/// by `max_symbolic_states` settles `incomplete`, `limit-reached`, naming
/// the limit.
#[trace("TC-690", "FR-235-AC-4")]
#[test]
fn vacuity_punctuality_and_budgets_settle_as_stated() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let stall = windowed(
        &["x"],
        &[("ping", &[])],
        "time invariant Stall when { true } { self.x <= 1 ms }\n",
        "always holds(true)",
    );
    let outcome = claim(&stall, ZoneCheckLimits::default(), &Cancel::new());
    let record = settle(&stall, &mut output_admission, &outcome, Err(fault()));
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoAdmittedBehaviour)
    ));

    let punctual = crate::timed_world::world(
        &document(&["x"], &[("go", &["phase"])]),
        TIMED,
        &format!(
            "{DENSE}temporal P using tt over (c: M::Call) clock \"model-time\" on origin \
             {{ always (holds(c.late) implies eventually[2 ms, 2 ms] holds(c.retried)) }}\n"
        ),
    );
    let span = punctual.package.checker_record().temporal_clause_facts()[0]
        .unsupported_punctual()
        .expect("a punctual interval");
    let disposed = UnsupportedItem::PunctualInterval { span };
    let record = settle_zone_check(
        ZoneItem::Unsupported(&disposed),
        settlement_request(
            &punctual,
            fsl_replay::CertifiedItem::Clause {
                claim: crate::zone_search::claim_occurrence(&punctual),
            },
            Default::default(),
            ExplorationLimits::default(),
        ),
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the unsupported item settles without native construction failure");
    assert_eq!(record.label(), ResultLabel::Unsupported);
    let TerminalValue::Unsupported(UnavailabilityCause::PunctualInterval { span: actual }) =
        record.value().native_value()
    else {
        panic!("the punctual interval is unsupported");
    };
    assert_eq!(*actual, span);
    assert_eq!(record.value().category(), Category::Unsupported);

    let tight = ZoneCheckLimits {
        max_symbolic_states: 2,
        ..ZoneCheckLimits::default()
    };
    let four = rpc(4);
    let stopped = claim(&four, tight, &Cancel::new());
    let record = settle(&four, &mut output_admission, &stopped, Err(fault()));
    let limit = record
        .value()
        .incomplete_cause()
        .expect("the original budget stop");
    assert!(matches!(
        limit,
        IncompleteCause::Stopped { stop }
            if stop.setting == Some(ModelCheckLimit::ZoneMaxSymbolicStates.setting())
                && stop.bound == Some(2)
    ));
    assert_eq!(
        ModelCheckLimit::ZoneMaxSymbolicStates.setting(),
        "zone_check.max_symbolic_states"
    );
}

/// FR-235-AC-5 (TC-710): FR-239-AC-5's outcome settles `refuted`,
/// `decisive-counterexample`, category violation, with the undefined
/// evaluation `division-by-zero` at position 2, time stamp 2, after
/// FR-237's replay reproduces it; the time-locked variant's
/// `Undecided(NoAdmittedBehaviour)` settles `inconclusive`,
/// `NoAdmittedBehaviour`.
#[trace("TC-710", "FR-235-AC-5")]
#[test]
fn an_undefined_timed_evaluation_settles_refuted() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let world = ticker(false);
    let outcome = claim(&world, ZoneCheckLimits::default(), &Cancel::new());
    let record = settle_zone_check(
        ZoneItem::Outcome(&outcome),
        settlement_request(
            &world,
            fsl_replay::CertifiedItem::Clause {
                claim: crate::zone_search::claim_occurrence(&world),
            },
            Default::default(),
            ExplorationLimits::default(),
        ),
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(
        (record.basis(), record.value().category()),
        (SettlementBasis::DecisiveCounterexample, Category::Violation)
    );
    let Some(CounterexampleKind::UndefinedEvaluation(undefined)) = record
        .into_counterexample()
        .map(|counterexample| counterexample.kind)
    else {
        panic!("an undefined evaluation");
    };
    assert_eq!(undefined.site.position, 2);
    assert_eq!(undefined.site.time.map(|time| time.stamp), Some(whole(2)));
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );

    let locked_world = ticker(true);
    let locked = claim(&locked_world, ZoneCheckLimits::default(), &Cancel::new());
    let record = settle(&locked_world, &mut output_admission, &locked, Err(fault()));
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoAdmittedBehaviour)
    ));
}

/// Part of FR-235-AC-1 (TC-690): an `Undecided(InsufficientData)` outcome,
/// a window read short of data, settles `inconclusive`, never `proved`,
/// under FR-127's `UndecidedSuccessor` until the spec names a cause (spec
/// gap STD-493). Not covered: an authored aggregate atom, which no TT-2
/// clause has yet.
#[trace("TC-690")]
#[test]
fn a_window_short_of_data_settles_inconclusive() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let world = retried_at("rational(5, 2) ms");
    let outcome = short_of_data_claim(&world);
    let record = settle(&world, &mut output_admission, &outcome, Err(fault()));
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor)
    ));
}

/// FR-237 "Evaluation" under the timed profile: a TT-2 counterexample
/// replays by evaluating the formula over the timed trace. `go` at 5/2 ms
/// passes `eventually[2 ms, 2 ms] holds(c.retried)` and reproduces; over
/// the model that never steps, the terminal-stutter lasso of
/// `eventually[0 ms, 3 ms] holds(c.retried)` reproduces on the idle tail.
#[trace("TC-692")]
#[test]
fn a_bounded_window_counterexample_replays_over_its_timed_trace() {
    for world in [
        crate::zone_search::retried_at("rational(5, 2) ms"),
        crate::zone_search::idle("eventually[0 ms, 3 ms] holds(c.retried)"),
    ] {
        let counterexample = violated(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
        let settlement = replay(&world, &counterexample).expect("replays");
        assert!(reproduced(&settlement), "{settlement:?}");
    }
}

/// A model over `operations` whose one clause is `eventually
/// holds(c.retried)` under infinite-trace, with the fairness set
/// `fairness` and the constraints `model`.
fn retrying(clocks: &[&str], operations: &[(&str, &[&str])], model: &str, fairness: &str) -> World {
    world(
        &document(clocks, operations),
        INFINITE,
        &format!(
            "{DENSE}{model}\
             temporal Retries using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ {fairness} eventually holds(c.retried) }}\n"
        ),
    )
}

/// `retry`, guarded by `x >= 5 ms`, sets `retried`; nothing else happens,
/// so the initial state at `x = 0` is quiescent and `retry` opens only
/// after a delay of 5.
fn late_retry(fairness: &str) -> World {
    retrying(
        &["x"],
        &[("retry", &["retried"])],
        "pre Retry using v on M::Call::retry { not self.retried and self.x >= 5 ms }\n\
         post Retried using v on M::Call::retry { self.retried }\n",
        fairness,
    )
}

/// The idle-tail counterexample at `world`'s initial state.
fn idle_tail(world: &World) -> TemporalCounterexample {
    payload(
        world,
        Vec::new(),
        CounterexampleKind::Formula,
        Some(Lasso {
            entry: 0,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        }),
    )
}

/// SR-1634001 FND-001 and FND-010: on the idle tail at `x = 0`, `retry`
/// (`x >= 5 ms`) opens at delay 5 and stays enabled, never taken. With no
/// fairness the counterexample to `eventually holds(c.retried)` reproduces
/// with the strong hint for `retry` at loop position 0; under `fair weak
/// retry` and under `fair strong retry` alike it is an unfair lasso, the
/// strong case read over the whole tail, not its first stutter window.
#[trace("TC-692")]
#[test]
fn strong_fairness_reads_the_whole_idle_tail() {
    let free = late_retry("");
    let (settlement, hints) = replay_with_hints(
        &free,
        &idle_tail(&free),
        false,
        &ExplorationLimits::default(),
    )
    .expect("replays");
    assert!(reproduced(&settlement), "{settlement:?}");
    let [hint] = hints.as_slice() else {
        panic!("one hint: {hints:?}");
    };
    assert_eq!(hint.suggested.kind(), FairnessKind::Strong);
    assert_eq!(hint.suggested.operation().name(), "retry");
    assert_eq!(hint.first_enabled_position, 0);
    for fairness in ["fair weak M::Call::retry;", "fair strong M::Call::retry;"] {
        let world = late_retry(fairness);
        let result = replay(&world, &idle_tail(&world));
        assert!(
            matches!(result, Err(ReplayRefusal::UnfairLasso { .. })),
            "{fairness}: {result:?}"
        );
    }
}

/// SR-1634001 FND-002: `go` posts `phase = 1` or `phase = 2`, two
/// successors under one transition identity, and `retry` is enabled at
/// phase 2 alone. Under `fair weak retry` the idle tail after the phase-1
/// successor reproduces, and the one after the phase-2 successor, whose
/// `retry` stays enabled and untaken, is an unfair lasso: fairness is read
/// on the recorded successor, not the first one with the identity.
#[trace("TC-692")]
#[test]
fn fairness_is_judged_on_the_recorded_successor() {
    let world = retrying(
        &["x"],
        &[("go", &["phase"]), ("retry", &["retried"])],
        "pre Go using v on M::Call::go { self.phase = 0 }\n\
         post Gone using v on M::Call::go { self.phase = 1 or self.phase = 2 }\n\
         pre Retry using v on M::Call::retry { self.phase = 2 and not self.retried }\n\
         post Retried using v on M::Call::retry { self.retried }\n",
        "fair weak M::Call::retry;",
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let start = timed
        .initial(&crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .remove(0);
    let successors: Vec<_> = timed
        .steps(&start, &mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .into_iter()
        .filter(|(step, _)| step.operation().contains("Call/go\""))
        .collect();
    assert_eq!(successors.len(), 2, "two successors of `go`");
    let mut outcomes = Vec::new();
    for (step, next) in &successors {
        let retries = timed
            .guarded_steps(next.discrete(), &mut crate::route::TestRoot::new().exec())
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .iter()
            .any(|guarded| guarded.operation().contains("Call/retry\""));
        let counterexample = payload(
            &world,
            vec![ModelStep {
                transition: step.transition().clone(),
                post_state: timed
                    .state_key(next, &crate::route::TestRoot::new().exec())
                    .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                delay: Some(whole(0)),
            }],
            CounterexampleKind::Formula,
            Some(Lasso {
                entry: 1,
                terminal_stutter: true,
                terminal_stutter_delay: None,
            }),
        );
        outcomes.push((retries, replay(&world, &counterexample)));
    }
    for (retries, result) in outcomes {
        if retries {
            assert!(
                matches!(result, Err(ReplayRefusal::UnfairLasso { .. })),
                "{result:?}"
            );
        } else {
            assert!(
                matches!(&result, Ok(settlement) if reproduced(settlement)),
                "{result:?}"
            );
        }
    }
}

/// SR-1634002 FND-001: fairness over a loop of steps. `ping` (`x >= 1 ms`)
/// resets `x`, and `retry` is guarded by `x >= 1 ms` too, so on the loop
/// of `ping` after 1 it is enabled at the one instant before each `ping`.
/// Under `fair weak retry` it is not enabled throughout, so the lasso is
/// fair and reproduces; under `fair strong retry` it is enabled infinitely
/// often and never taken, an unfair lasso.
#[trace("TC-692")]
#[test]
fn a_timed_loop_is_weakly_fair_and_strongly_unfair() {
    let looping = |fairness: &str| {
        retrying(
            &["x"],
            &[("ping", &["x"]), ("retry", &["retried"])],
            "pre Ping using v on M::Call::ping { self.x >= 1 ms }\n\
             post Pinged using v on M::Call::ping { self.x = 0 ms }\n\
             pre Retry using v on M::Call::retry { not self.retried and self.x >= 1 ms }\n\
             post Retried using v on M::Call::retry { self.retried }\n",
            fairness,
        )
    };
    let lasso = |world: &World| {
        payload(
            world,
            walk(world, &[("ping", whole(1))]),
            CounterexampleKind::Formula,
            Some(Lasso {
                entry: 0,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            }),
        )
    };
    let weak = looping("fair weak M::Call::retry;");
    let settlement = replay(&weak, &lasso(&weak)).expect("replays");
    assert!(reproduced(&settlement), "{settlement:?}");
    let strong = looping("fair strong M::Call::retry;");
    let result = replay(&strong, &lasso(&strong));
    assert!(
        matches!(result, Err(ReplayRefusal::UnfairLasso { .. })),
        "{result:?}"
    );
}

/// SR-1634001 FND-003 (FR-236 "Timed lasso"): `ping` (`x >= 1 ms`) resets
/// `x` and never `y`, which no constraint reads, so the model's largest
/// constant is 1. The loop of one `ping` after 1 entered at `y = 2` closes:
/// `x` returns to 0 and `y` runs free above 1. Entered at `y = 1` it does
/// not, since `y` is not above the constant there.
#[trace("TC-692")]
#[test]
fn a_loop_closes_with_a_free_running_clock() {
    let world = retrying(
        &["x", "y"],
        &[("ping", &["x"])],
        "pre Ping using v on M::Call::ping { self.x >= 1 ms }\n\
         post Pinged using v on M::Call::ping { self.x = 0 ms }\n",
        "",
    );
    let lasso = |pings: usize, entry: usize| {
        let moves: Vec<_> = (0..pings).map(|_| ("ping", whole(1))).collect();
        payload(
            &world,
            walk(&world, &moves),
            CounterexampleKind::Formula,
            Some(Lasso {
                entry,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            }),
        )
    };
    let settlement = replay(&world, &lasso(3, 2)).expect("replays");
    assert!(reproduced(&settlement), "{settlement:?}");
    let (cause, _) = refusal(replay(&world, &lasso(2, 1)));
    assert_eq!(cause, ModelTraceRefusal::LoopOpen { entry: 1, steps: 2 });
}

/// SR-1634001 FND-009 and SR-1634002 FND-005: a `final_delay` on a formula
/// counterexample, and a lasso on a time-lock, are refused, as are a
/// missing step delay and a time-lock with no `final_delay`; `go` after
/// delay 2 into `Lock`'s B breaks its time invariant `Locked` (`x <= 1`).
#[trace("TC-692")]
#[test]
fn malformed_timed_counterexamples_are_refused() {
    let three = rpc(3);
    let counterexample = violated(claim(&three, ZoneCheckLimits::default(), &Cancel::new()));
    let stray = TemporalCounterexample {
        final_delay: Some(whole(1)),
        closure_stutters: Vec::new(),
        ..counterexample.fixture_copy()
    };
    let (cause, code) = refusal(replay(&three, &stray));
    assert_eq!(cause, ModelTraceRefusal::StrayFinalDelay);
    assert_eq!(code, Code::InvalidRuntimeInput);
    let mut undelayed = counterexample;
    undelayed.prefix[0].delay = None;
    let (cause, _) = refusal(replay(&three, &undelayed));
    assert_eq!(cause, ModelTraceRefusal::MissingDelay { step: Some(0) });

    let locked = strict("> 3");
    let looped = TemporalCounterexample {
        lasso: Some(Lasso {
            entry: 1,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        }),
        ..time_lock(&locked)
    };
    let (cause, _) = refusal(replay_on(
        &locked,
        &looped,
        true,
        &ExplorationLimits::default(),
    ));
    assert_eq!(cause, ModelTraceRefusal::TimeLockLasso);
    let undelayed = TemporalCounterexample {
        final_delay: None,
        closure_stutters: Vec::new(),
        ..time_lock(&locked)
    };
    let (cause, _) = refusal(replay_on(
        &locked,
        &undelayed,
        true,
        &ExplorationLimits::default(),
    ));
    assert_eq!(cause, ModelTraceRefusal::MissingDelay { step: None });

    // `go` after 2 records the state it reaches, which `Locked` forbids.
    let world = lock();
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let delayed = timed
        .delay(
            &timed
                .initial(&crate::route::TestRoot::new().exec())
                .unwrap_or_else(|stop| std::panic::panic_any(stop))
                .remove(0),
            &whole(2),
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .expect("A admits the delay");
    let go = timed
        .guarded_steps(
            delayed.discrete(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .into_iter()
        .find(|step| step.operation().contains("Call/go\""))
        .expect("`go` is enabled");
    let reached = TimedState::new(
        go.post().clone(),
        go.reset(delayed.clocks(), fixture_bounds(), fixture_storage())
            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
    );
    let late = payload(
        &world,
        vec![ModelStep {
            transition: go.transition().clone(),
            post_state: timed
                .state_key(&reached, &crate::route::TestRoot::new().exec())
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
            delay: Some(whole(2)),
        }],
        CounterexampleKind::Formula,
        None,
    );
    let (cause, _) = refusal(replay(&world, &late));
    assert_eq!(
        cause,
        ModelTraceRefusal::TargetInvariant {
            step: 0,
            invariant: "Locked".to_owned(),
        }
    );
}

/// SR-1634002 FND-002: under a tick source of period 5 ms, `go` moves
/// phase 0 to 1 and `tick` is always enabled. `go` after delay 0 violates
/// `always holds(c.phase = 0)` and reproduces, since its endpoint ticks
/// forever; after delay 1 it is refused, a tick source admitting no
/// positive delay.
#[trace("TC-692")]
#[test]
fn a_tick_source_replays_by_its_ticks() {
    let world = world(
        &document(&[], &[("go", &["phase"]), ("tick", &[])]),
        INFINITE,
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M tick M::Call::tick period 5 ms unit ms;\n\
         pre Go using v on M::Call::go { self.phase = 0 }\n\
         post Gone using v on M::Call::go { self.phase = 1 }\n\
         temporal StaysA using inf over (c: M::Call) clock \"model-steps\" on origin \
         { always holds(c.phase = 0) }\n",
    );
    let at = |delay: Rational| {
        let mut counterexample = payload(
            &world,
            walk(&world, &[("go", whole(0))]),
            CounterexampleKind::Formula,
            None,
        );
        counterexample.prefix[0].delay = Some(delay);
        counterexample
    };
    let settlement = replay(&world, &at(whole(0))).expect("replays");
    assert!(reproduced(&settlement), "{settlement:?}");
    let (cause, _) = refusal(replay(&world, &at(whole(1))));
    assert_eq!(
        cause,
        ModelTraceRefusal::DelayNotAdmissible {
            step: Some(0),
            delay: whole(1),
            bar: DelayBar::TickSource,
        }
    );
}

/// SR-1634002 FND-003 (FR-235-AC-1's remaining rows): `Undecided(
/// LassoNotConcretized)` settles `inconclusive`, `unsettled`; a violation
/// whose replay a limit stops settles V-7, FR-360 `failed`, execution
/// `resource-incomplete`, basis `unavailable`; a reproduced `Deadlock`
/// counterexample settles `refuted`, `decisive-counterexample`; and a
/// deadlock found only after a delay settles as `LassoNotConcretized`
/// (spec gap STD-493).
#[trace("TC-690", "FR-235-AC-1")]
#[test]
fn the_remaining_timed_rows_settle_as_stated() {
    let world = rpc(3);
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    for cause in [
        fsl_analyze::zone_check::ZoneUndecided::LassoNotConcretized,
        fsl_analyze::zone_check::ZoneUndecided::DeadlockAfterDelay,
    ] {
        let outcome: Outcome = ZoneCheckOutcome::Undecided {
            cause,
            limit_reached: None,
            stats: ZoneStats::default(),
            non_zeno: None,
        };
        let record = settle(&world, &mut output_admission, &outcome, Err(fault()));
        assert!(matches!(
            (record.value()).native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::LassoNotConcretized)
        ));
        assert_eq!(
            (record.label(), record.basis(), record.value().category()),
            (
                ResultLabel::Inconclusive,
                SettlementBasis::Unsettled,
                Category::Inconclusive
            )
        );
    }

    let world = crate::zone_dense::zone_dense_fixtures::latching_timers("");
    let deadlock = crate::zone_search::deadlock(&world);
    assert!(
        matches!(&deadlock, ZoneCheckOutcome::Violated { counterexample, .. }
        if counterexample.kind == CounterexampleKind::Deadlock)
    );
    let record = settle_zone_check(
        ZoneItem::Outcome(&deadlock),
        settlement_request(
            &world,
            fsl_replay::CertifiedItem::DeadlockFreedom,
            Default::default(),
            ExplorationLimits::default(),
        ),
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the independent checker reproduces the native deadlock");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(
        (record.label(), record.basis(), record.value().category()),
        (
            ResultLabel::Refuted,
            SettlementBasis::DecisiveCounterexample,
            Category::Violation
        )
    );
    assert!(record.counterexample().is_some());
}

/// A one-object model `model` over `clocks` and `operations`, with the
/// claim `always holds(true)`, which replay of a derived item reads past.
fn trap_world(time: &str, clocks: &[&str], operations: &[(&str, &[&str])], model: &str) -> World {
    world(
        &document(clocks, operations),
        INFINITE,
        &format!(
            "{time}{model}temporal Any using inf over (c: M::Call) clock \"model-steps\" on \
             origin {{ always holds(true) }}\n"
        ),
    )
}

/// EN-6's time-lock counterexample over `world`, which replay reproduces.
fn reproduced_time_lock(world: &World) -> TemporalCounterexample {
    let counterexample = violated(time_lock_item(world));
    assert_eq!(counterexample.kind, CounterexampleKind::TimeLock);
    assert_reproduced(
        &(replay_on(world, &counterexample, true, &ExplorationLimits::default()).expect("replays")),
        &(ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: None,
        }),
    );
    counterexample
}

/// FR-240's search over trapped valuations of every shape, each reported
/// lock replayed (FR-237):
/// - a diagonal trap reached by a step: `r` resets `x`, and `go` needs
///   `x >= 2` before `y` reaches 3, so after `r` at `y > 1` only `r`
///   loops;
/// - an open boundary: `go` leaves while `x < 1`, so from `x = 1` on, held
///   to `x <= 2`, only `ping` loops: the least delay into the trap is 1;
/// - a Zeno reset loop: `ping` resets `x` under `x <= 0`, so time never
///   passes;
/// - a tick source: after `work`, only `spin` loops and no tick comes.
#[trace("TC-695")]
#[test]
fn trapped_valuations_of_every_shape_are_found() {
    let diagonal = trap_world(
        DENSE,
        &["x", "y"],
        &[("go", &["phase"]), ("r", &["x"])],
        "pre Go using v on M::Call::go { self.phase = 0 and self.x >= 2 ms }\n\
         post Gone using v on M::Call::go { self.phase = 1 }\n\
         pre R using v on M::Call::r { self.phase = 0 }\n\
         post Reset using v on M::Call::r { self.x = 0 ms }\n\
         time invariant Hold when { self.phase = 0 } { self.y <= 3 ms }\n",
    );
    let found = reproduced_time_lock(&diagonal);
    assert_eq!(found.prefix.len(), 1);
    assert!(found.prefix[0].transition.operation().contains("Call/r\""));

    let open = trap_world(
        DENSE,
        &["x"],
        &[("go", &["phase"]), ("ping", &[])],
        "pre Go using v on M::Call::go { self.phase = 0 and self.x < 1 ms }\n\
         post Gone using v on M::Call::go { self.phase = 1 }\n\
         pre Ping using v on M::Call::ping { self.phase = 0 }\n\
         time invariant Hold when { self.phase = 0 } { self.x <= 2 ms }\n",
    );
    let found = reproduced_time_lock(&open);
    assert!(found.prefix.is_empty());
    assert_eq!(found.final_delay, Some(whole(1)));

    let zeno = trap_world(
        DENSE,
        &["x"],
        &[("ping", &["x"])],
        "post Pinged using v on M::Call::ping { self.x = 0 ms }\n\
         time invariant Frozen when { true } { self.x <= 0 ms }\n",
    );
    let found = reproduced_time_lock(&zeno);
    assert!(found.prefix.is_empty());
    assert_eq!(found.final_delay, Some(whole(0)));

    let ticks = trap_world(
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M tick M::Call::tick period 1 ms unit ms;\n",
        &[],
        &[("work", &["phase"]), ("tick", &[]), ("spin", &[])],
        "pre Tick using v on M::Call::tick { self.phase = 0 }\n\
         pre Work using v on M::Call::work { self.phase = 0 }\n\
         post Worked using v on M::Call::work { self.phase = 1 }\n\
         pre Spin using v on M::Call::spin { self.phase = 1 }\n",
    );
    let found = reproduced_time_lock(&ticks);
    assert_eq!(found.prefix.len(), 1);
    assert!(found.prefix[0]
        .transition
        .operation()
        .contains("Call/work\""));
}

/// FR-240's order: at one node a local time-lock comes before a non-local
/// one, and the first lock in canonical order is reported. Where `go`
/// leaves while `x < 1` and nothing else is enabled under `x <= 2`, the
/// valuations from 1 are trapped and `x = 2` is a local time-lock: the
/// local one is reported, after delay 2. Over the time-locked `Ticker`,
/// whose last state holds a local time-lock, the initial node's trap comes
/// first.
#[trace("TC-695")]
#[test]
fn a_local_lock_comes_first_at_a_node_and_the_first_node_first() {
    let both = trap_world(
        DENSE,
        &["x"],
        &[("go", &["phase"])],
        "pre Go using v on M::Call::go { self.phase = 0 and self.x < 1 ms }\n\
         post Gone using v on M::Call::go { self.phase = 1 }\n\
         time invariant Hold when { self.phase = 0 } { self.x <= 2 ms }\n",
    );
    let found = reproduced_time_lock(&both);
    assert!(found.prefix.is_empty());
    assert_eq!(found.final_delay, Some(whole(2)));

    let first = violated(time_lock_item(&ticker(true)));
    assert!(first.prefix.is_empty());
    assert_eq!(first.final_delay, Some(whole(0)));
}

/// Part of FR-415-AC-13 (TC-367), SR-1676002 FND-002: EN-6 over a timed
/// subject whose bound `max_clocks` is 1, below the two live clocks `x` and
/// `y` of `Call`, stops `LimitReached(MaxClocks(1))` when it expands the
/// initial state, and the outcome settles `incomplete` `limit-reached`
/// naming `max_clocks`, its value 1 and the setting
/// `model_check.max_clocks`. Under a bound of 2 the claim is decided. Not
/// covered: the request's `limits.max_clocks` member, whose request schema
/// (FR-368) this crate does not read.
#[trace("FSpec-TC-367")]
#[test]
fn live_clocks_beyond_max_clocks_settle_limit_reached() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let world = crate::zone_search::rpc_world(
        &document(
            &["x", "y"],
            &[
                ("send", &["phase", "inflight", "late", "x"]),
                ("reply", &["phase", "inflight", "late"]),
                ("timeout", &["phase"]),
                ("reset", &["phase"]),
            ],
        ),
        4,
        INFINITE,
        "temporal NoLateReply using inf over (c: M::Call) clock \"model-steps\" on origin \
         { always holds(not c.late) }\n",
    );
    let decided = |max_clocks: u64| {
        let system = world.system();
        let timed = TimedSystem::with_max_clocks(
            &system,
            "M",
            std::num::NonZeroU64::new(max_clocks).expect("positive"),
            &crate::route::TestRoot::new().exec(),
        )
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
        let node = &world.package.checked().temporal_clauses()[0];
        let letters = system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .expect("letters");
        fsl_analyze::zone_check::check_timed_model(
            fsl_analyze::zone_check::ZoneCheckRequest {
                subject: &timed,
                item: fsl_analyze::zone_check::ZoneCheckItem::Clause {
                    clause: node.clause(),
                    letters: &letters,
                },
                obligation: fsl_route::deadlock::ItemObligation {
                    subject: serde_json::Value::String(crate::zone_search::SUBJECT.to_owned()),
                    kind: fsl_route::deadlock::ObligationKind::Authored(
                        fsl_replay::node_occurrence(node),
                    ),
                    reductions: fsl_route::reductions::ObligationReductions::default(),
                },
                limits: ZoneCheckLimits::default(),
                reductions: &fsl_route::reductions::Reductions::default(),
            },
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal))
    };
    let stopped = decided(1);
    assert!(
        matches!(
            stopped,
            ZoneCheckOutcome::Stopped {
                cause: fsl_analyze::zone_check::ZoneStop::LimitReached(
                    fsl_analyze::zone_check::ZoneCheckLimit::MaxClocks(1)
                ),
                ..
            }
        ),
        "{stopped:?}"
    );
    let record = settle(&world, &mut output_admission, &stopped, Err(fault()));
    assert!(matches!(
        (record.value()).incomplete_cause(),
        Some(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxClocks.setting()) && stop.bound == Some(1)
    ));
    assert_eq!(ModelCheckLimit::MaxClocks.as_str(), "max_clocks");
    assert_eq!(
        ModelCheckLimit::MaxClocks.setting(),
        "model_check.max_clocks"
    );
    assert!(
        matches!(decided(2), ZoneCheckOutcome::Holds { .. }),
        "{:?}",
        decided(2)
    );
}
