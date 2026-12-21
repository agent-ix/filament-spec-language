// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::{ExactProbabilityValue, ProbabilityDocumentLimit};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn at(p: bool) -> Observed {
    Observed {
        p,
        ..Observed::default()
    }
}

fn ab(a: bool, b: bool) -> Observed {
    Observed { a, b, p: false }
}

fn with_check<T>(body: impl FnOnce(&ProbabilityCheck<'_>) -> T) -> T {
    let limits = crate::probability_certificate::document::tests::limits();
    let cancel = Cancel::new();
    let bounds = ProbabilityBounds::new(&limits, &cancel);
    let check = ProbabilityCheck::start(&bounds);
    body(&check)
}

fn int(value: i64) -> Rational {
    with_check(|check| super::int(check, value).expect("fixture integer fits"))
}

fn start_window(query: &WindowQuery, observed: Observed) -> Window {
    with_check(|check| query.initial(observed, check).expect("window starts"))
}

fn wait_window(query: &WindowQuery, window: &Window, units: u64) -> Window {
    query.advance(window, units).expect("window advances")
}

fn fire_window(query: &WindowQuery, window: &Window, reward: i64, observed: Observed) -> Window {
    with_check(|check| {
        query
            .fire(
                window,
                &super::int(check, reward).expect("fixture integer fits"),
                observed,
                check,
            )
            .expect("window fires")
    })
}

fn tail_window(query: &WindowQuery, window: &Window) -> Window {
    query.tail(window).expect("window tails")
}

#[derive(Clone, Copy)]
enum Event {
    Wait(u64),
    Fire(i64, Observed),
    Tail,
}

fn run(query: &WindowQuery, first: Observed, events: &[Event]) -> Window {
    events
        .iter()
        .fold(start_window(query, first), |window, event| match *event {
            Event::Wait(units) => wait_window(query, &window, units),
            Event::Fire(reward, seen) => fire_window(query, &window, reward, seen),
            Event::Tail => tail_window(query, &window),
        })
}

fn delay_fraction(horizon: u64, scale: u64) -> WindowQuery {
    WindowQuery {
        horizon,
        kind: WindowKind::Fraction {
            weight: FractionWeight::Delay { scale },
            compare: None,
        },
    }
}

fn with_arithmetic<T>(f: impl FnOnce(&mut Arithmetic<'_, '_>) -> T) -> T {
    let limits = crate::probability_certificate::document::tests::limits();
    let cancel = Cancel::new();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    f(&mut Arithmetic {
        limits,
        meter,
        storage: &mut storage,
        cancel: &cancel,
    })
}

#[test]
#[trace(
    "FR-196-AC-32",
    "FR-921-AC-38",
    "FSpec-FR-725-AC-23",
    "FSpec-FR-725-AC-24"
)]
fn delay_fraction_holds_actual_reading_and_clips_private_waits() {
    let query = delay_fraction(5, 1);
    let whole = run(
        &query,
        at(false),
        &[Event::Wait(2), Event::Fire(99, at(true)), Event::Wait(10)],
    );
    let split = run(
        &query,
        at(false),
        &[
            Event::Wait(1),
            Event::Wait(1),
            Event::Fire(0, at(true)),
            Event::Wait(1),
            Event::Wait(2),
            Event::Wait(7),
        ],
    );
    assert_eq!(whole, split);
    assert_eq!(
        whole,
        Window {
            w: 5,
            monitor: Monitor::DelayClosed { ticks: 3 }
        }
    );
    // An operation at the right endpoint has zero duration and cannot reopen H.
    assert_eq!(fire_window(&query, &whole, 123, at(false)), whole);
    with_arithmetic(|work| {
        assert_eq!(
            query.payoff_with(&whole, work).unwrap(),
            Some(Payoff::Value(ratio(3, 5)))
        )
    });
}

#[test]
#[trace("FR-196-AC-32", "FR-920-AC-15", "FR-921-AC-38", "FSpec-FR-725-AC-25")]
fn delay_fraction_serializes_physical_sums_and_fills_quiescent_suffix() {
    let query = delay_fraction(5, 2);
    let window = run(
        &query,
        at(false),
        &[
            Event::Wait(2),
            Event::Fire(0, at(true)),
            Event::Wait(1),
            Event::Tail,
        ],
    );
    let keyed = Keyed {
        window,
        pending: false,
        query: Rc::new(query),
        reward: None,
    };
    assert_eq!(keyed.monitor_json(), json!(["fraction", null, "complete"]));
    with_arithmetic(|work| {
        assert_eq!(
            keyed.delay_sums(work).unwrap(),
            Some((ratio(3, 2), ratio(5, 2)))
        );
        assert_eq!(settled(&keyed, work).unwrap(), Some((ratio(3, 5), false)));
    });
}

#[test]
#[trace("FR-921-AC-38", "FSpec-FR-407-AC-27", "FSpec-FR-407-AC-28")]
fn delay_fraction_distinguishes_time_lock_from_quiescence_and_zero_window() {
    let query = delay_fraction(5, 1);
    let open = wait_window(&query, &start_window(&query, at(true)), 2);
    with_arithmetic(|work| {
        assert_eq!(
            query.locked_with(&open, work).unwrap(),
            Payoff::Value(int(0))
        );
        let tail = tail_window(&query, &open);
        assert_eq!(
            query.payoff_with(&tail, work).unwrap(),
            Some(Payoff::Value(int(1)))
        );
        let zero = delay_fraction(0, 1);
        assert_eq!(
            zero.payoff_with(&start_window(&zero, at(true)), work)
                .unwrap(),
            Some(Payoff::Undefined)
        );
    });
}

#[test]
#[trace("FR-921-AC-38")]
fn delay_fraction_physical_scalars_use_original_storage_and_cancel() {
    let query = delay_fraction(5, 2);
    let keyed = Keyed {
        window: wait_window(&query, &start_window(&query, at(true)), 3),
        pending: false,
        query: Rc::new(query),
        reward: None,
    };
    with_arithmetic(|work| {
        work.limits.storage_bytes = 0;
        assert!(matches!(
            keyed.delay_sums(work),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        assert_eq!(*work.storage, 0);
    });
    with_arithmetic(|work| {
        work.cancel.cancel(filament_exact::CancelCause::Deadline);
        assert!(matches!(
            keyed.delay_sums(work),
            Err(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        ));
        assert_eq!(*work.storage, 0);
    });
}

#[test]
#[trace("FR-921-AC-38")]
fn delay_fraction_authenticates_original_clock_free_given_source() {
    let document = crate::timed_world::document(&["x"], &[("read", &[])]);
    let body = format!("{}\npre ReadReady using v on M::Call::read {{ self.x > 0 ms }}\npost Same using v on M::Call::read {{ true }}\ndelay M::Call::read ~ discrete {{ 2 ms: 1 }};\nworkload W on M {{ weight Call::read = 1; }}\nprobabilistic Clock using ev on M over (c: M::Call) under W on origin {{ mean of (fraction holds(c.x <= 1 ms) over [0, 5 ms] weighted by delay) <= 0.7 }}\nprobabilistic Data using ev on M over (c: M::Call) under W on origin {{ mean of (fraction holds(c.late) over [0, 5 ms] weighted by delay) <= 0.7 }}\nprobabilistic Huge using ev on M over (c: M::Call) under W on origin {{ mean of (fraction holds(c.late) over [0, 340282366920938463463374607431768211456 ms] weighted by delay) <= 0.7 }}", crate::timed_world::DENSE);
    let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
    let system = world.system();
    let claims = world.package.checked().probabilistic_model().claims();
    let limits = crate::probability_certificate::document::tests::limits();
    let cancel = Cancel::new();
    let mut storage = 0;
    let clock = claims.iter().find(|claim| claim.name() == "Clock").unwrap();
    assert!(fsl_semantics::check::claim_reads_clock(clock));
    assert!(matches!(
        with_check(|check| window_claim(&system, clock, 1, limits, &cancel, &mut storage, check)),
        Err(ProbabilityDocumentError::Unsupported)
    ));
    let huge = claims.iter().find(|claim| claim.name() == "Huge").unwrap();
    let (horizon, ..) = claim_measure(huge).unwrap();
    assert!(horizon.numerator().magnitude_bits() > 128);
    let mut oversize_storage = 0;
    assert!(matches!(
        with_check(|check| {
            window_claim(
                &system,
                huge,
                1,
                limits,
                &cancel,
                &mut oversize_storage,
                check,
            )
        }),
        Err(ProbabilityDocumentError::Unsupported)
    ));
    assert_eq!(
        oversize_storage, 0,
        "oversize stops before retaining the new Delay query"
    );
    let data = claims.iter().find(|claim| claim.name() == "Data").unwrap();
    assert!(!fsl_semantics::check::claim_reads_clock(data));
    let admitted =
        with_check(|check| window_claim(&system, data, 1, limits, &cancel, &mut storage, check))
            .unwrap()
            .unwrap();
    let fixture = FixtureContext::new();
    let mut eval = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "fixture.builder",
            pending: "fixture.pending",
        },
    );
    let timed = TimedSystem::for_subject(&system, data.subject(), &eval).unwrap();
    let initial = timed
        .initial(&eval)
        .expect("the timed initial states construct")
        .remove(0);
    let delayed = timed.delay(&initial, &int(2), &mut eval).unwrap().unwrap();
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let initial_key = system
        .state_key(initial.discrete(), identity, &mut eval)
        .unwrap()
        .0;
    let delayed_key = system
        .state_key(delayed.discrete(), identity, &mut eval)
        .unwrap()
        .0;
    assert_eq!(initial_key, delayed_key);
    let binding = with_check(|check| {
        claim_binding(&system, data, check.bounds(), check.storage())
            .unwrap()
            .unwrap()
            .reference
    });
    let before = with_check(|check| {
        admitted
            .watch
            .read(&system, Some(&binding), initial.discrete(), check)
            .unwrap()
    });
    let after = with_check(|check| {
        admitted
            .watch
            .read(&system, Some(&binding), delayed.discrete(), check)
            .unwrap()
    });
    assert_eq!(before, after);
    let steps = timed.guarded_steps(delayed.discrete(), &mut eval).unwrap();
    assert!(!steps.is_empty());
    for step in steps {
        let post = step.post();
        assert_eq!(
            system.state_key(post, identity, &mut eval).unwrap().0,
            delayed_key
        );
        assert_eq!(
            with_check(|check| admitted
                .watch
                .read(&system, Some(&binding), post, check)
                .unwrap()),
            before
        );
    }
}

fn fraction(horizon: u64, weighted: bool) -> WindowQuery {
    WindowQuery {
        horizon,
        kind: WindowKind::Fraction {
            weight: if weighted {
                FractionWeight::Reward
            } else {
                FractionWeight::Positions
            },
            compare: None,
        },
    }
}

fn steps(horizon: u64, c: i64) -> WindowQuery {
    WindowQuery {
        horizon,
        kind: WindowKind::Steps(MeasureComparison::Le, int(c)),
    }
}

fn accumulate(horizon: u64, c: i64) -> WindowQuery {
    WindowQuery {
        horizon,
        kind: WindowKind::Accumulate(MeasureComparison::Le, int(c)),
    }
}

fn paid(query: &WindowQuery, window: &Window) -> Rational {
    with_check(
        |check| match query.payoff(window, check).expect("window payoff") {
            Some(Payoff::Value(value)) => value,
            other => panic!("expected a decided value, got {other:?}"),
        },
    )
}

/// TC-709's `Send`: `send` at 2 ms (cost 1, `phase` 0 to 1), `reply`
/// `reply_ms` later (cost 3, `phase` 1 to 2), then the idle tail.
fn send(reply_ms: u64, read: impl Fn(u8) -> Observed) -> (Observed, [Event; 5]) {
    (
        read(0),
        [
            Event::Wait(2),
            Event::Fire(1, read(1)),
            Event::Wait(reply_ms),
            Event::Fire(3, read(2)),
            Event::Tail,
        ],
    )
}

/// FSpec FR-407-AC-27 by hand: positions at 0 and 2, the second a
/// time-lock, `P` only at the first, its leaving step reward 1. `[0, 5]`:
/// 0 and 0; `[0, 1]`: 1 and 1; `[0, 2]`: `1/2` unweighted, 1 weighted.
#[test]
#[trace("FSpec-FR-407-AC-27")]
fn checker_reads_a_time_lock_against_the_window_end() {
    let events = [Event::Wait(2), Event::Fire(1, at(false))];
    let rows = [
        (5, false, int(0)),
        (5, true, int(0)),
        (1, false, int(1)),
        (1, true, int(1)),
        (2, false, ratio(1, 2)),
        (2, true, int(1)),
    ];
    for (horizon, weighted, expected) in rows {
        let query = fraction(horizon, weighted);
        let window = run(&query, at(true), &events);
        assert_eq!(
            with_check(|check| query.locked(&window, check).expect("window lock")),
            Payoff::Value(expected),
            "[0, {horizon}] weighted {weighted}"
        );
    }
}

/// FSpec FR-407-AC-22: stamps 0, 2, 7, rewards 1 and 3, `P` at the
/// second: `3/4` over `[0, 5]`; the second beginning the idle tail: 0.
#[test]
#[trace("FSpec-FR-407-AC-22")]
fn checker_weighs_a_position_by_the_step_leaving_it() {
    let query = fraction(5, true);
    let window = run(
        &query,
        at(false),
        &[
            Event::Wait(2),
            Event::Fire(1, at(true)),
            Event::Wait(5),
            Event::Fire(3, at(false)),
        ],
    );
    assert_eq!(paid(&query, &window), ratio(3, 4));
    let tail = run(
        &query,
        at(false),
        &[Event::Wait(2), Event::Fire(1, at(true)), Event::Tail],
    );
    assert_eq!(paid(&query, &tail), int(0));
}

/// FSpec FR-407-AC-21's vectors read from position 0: `2/3`, `1/3` and,
/// over `[0, 0]`, `1/2`.
#[test]
// No route reaches the unweighted fraction yet (QSL-3495): this pins the
// monitor's branch and verifies no criterion.
fn checker_divides_an_unweighted_window_by_its_positions() {
    let query = fraction(5, false);
    let first = run(
        &query,
        at(false),
        &[
            Event::Wait(1),
            Event::Fire(0, at(true)),
            Event::Wait(4),
            Event::Fire(0, at(true)),
            Event::Wait(1),
            Event::Fire(0, at(false)),
        ],
    );
    assert_eq!(paid(&query, &first), ratio(2, 3));
    let second = run(
        &query,
        at(false),
        &[
            Event::Wait(5),
            Event::Fire(0, at(true)),
            Event::Fire(0, at(false)),
            Event::Wait(1),
            Event::Fire(0, at(false)),
        ],
    );
    assert_eq!(paid(&query, &second), ratio(1, 3));
    let point = fraction(0, false);
    let third = run(
        &point,
        at(true),
        &[
            Event::Fire(0, at(false)),
            Event::Wait(1),
            Event::Fire(0, at(false)),
        ],
    );
    assert_eq!(paid(&point, &third), ratio(1, 2));
}

/// FSpec FR-407-AC-23: stamps 0, 2, 2, 7, rewards 1, 3, 2, within 5.
#[test]
#[trace("FSpec-FR-407-AC-23")]
fn checker_counts_steps_and_cost_from_a_to_b() {
    let events = |seen: [Observed; 4]| {
        [
            Event::Wait(2),
            Event::Fire(1, seen[1]),
            Event::Fire(3, seen[2]),
            Event::Wait(5),
            Event::Fire(2, seen[3]),
        ]
    };
    let b_third = [
        ab(true, false),
        ab(false, false),
        ab(false, true),
        ab(false, false),
    ];
    let window = run(&steps(5, 9), b_third[0], &events(b_third));
    assert_eq!(
        window.monitor,
        Monitor::Reached(Some(with_check(|check| {
            filament_exact::StorageBox::admitted(int(2), check.bounds(), check.storage())
                .expect("fixture value is admitted")
        })))
    );
    let window = run(&accumulate(5, 9), b_third[0], &events(b_third));
    assert_eq!(
        window.monitor,
        Monitor::Reached(Some(with_check(|check| {
            filament_exact::StorageBox::admitted(int(4), check.bounds(), check.storage())
                .expect("fixture value is admitted")
        })))
    );
    let b_fourth = [
        ab(true, false),
        ab(false, false),
        ab(false, false),
        ab(false, true),
    ];
    for query in [steps(5, 9), accumulate(5, 9)] {
        assert!(matches!(
            run(&query, b_fourth[0], &events(b_fourth)).monitor,
            Monitor::Censored(_)
        ));
    }
    let a_fourth = [
        ab(false, false),
        ab(false, false),
        ab(false, false),
        ab(true, true),
    ];
    for query in [steps(5, 9), accumulate(5, 9)] {
        assert_eq!(
            run(&query, a_fourth[0], &events(a_fourth)).monitor,
            Monitor::Unactivated
        );
    }
}

/// FSpec FR-407-AC-26's `steps` readings within 4: censored over stamps
/// 0, 3, 6; not activated over stamps 0, 9, 12.
#[test]
#[trace("FSpec-FR-407-AC-26")]
fn checker_starts_the_window_at_position_zero() {
    let query = steps(4, 9);
    let censored = run(
        &query,
        ab(false, false),
        &[
            Event::Wait(3),
            Event::Fire(0, ab(true, false)),
            Event::Wait(3),
            Event::Fire(0, ab(false, true)),
        ],
    );
    assert!(matches!(censored.monitor, Monitor::Censored(_)));
    let late = run(
        &query,
        ab(false, false),
        &[
            Event::Wait(9),
            Event::Fire(0, ab(true, false)),
            Event::Wait(3),
            Event::Fire(0, ab(false, true)),
        ],
    );
    assert_eq!(late.monitor, Monitor::Unactivated);
}

/// FSpec FR-421-AC-15: `3/4` over `[0, 5]`, 0 over `[0, 1]`, and `3/4`
/// with `reply` at 3 ms.
#[test]
#[trace("FSpec-FR-421-AC-15")]
fn checker_send_weighted_fraction_rows() {
    for (reply, horizon, expected) in [(10, 5, ratio(3, 4)), (10, 1, int(0)), (3, 5, ratio(3, 4))] {
        let query = fraction(horizon, true);
        let (first, events) = send(reply, |phase| at(phase == 1));
        assert_eq!(
            paid(&query, &run(&query, first, &events)),
            expected,
            "reply {reply} over [0, {horizon}]"
        );
    }
}

/// FSpec FR-421-AC-16: 2 steps and cost 4 within 12, each paying 1.
#[test]
#[trace("FSpec-FR-421-AC-16")]
fn checker_send_steps_and_cost_within_twelve() {
    for query in [steps(12, 2), accumulate(12, 4)] {
        let (first, events) = send(10, |phase| ab(phase == 0, phase == 2));
        assert_eq!(paid(&query, &run(&query, first, &events)), int(1));
    }
}

/// FSpec FR-421-AC-17: from `phase = 1` within 11, read from position 0,
/// both measures are censored and `<= 5` pays 0.
#[test]
#[trace("FSpec-FR-421-AC-17")]
fn checker_send_window_from_origin_censors() {
    for query in [steps(11, 5), accumulate(11, 5)] {
        let (first, events) = send(10, |phase| ab(phase == 1, phase == 2));
        let window = run(&query, first, &events);
        assert!(matches!(window.monitor, Monitor::Censored(_)));
        assert_eq!(window.w, 12);
        assert_eq!(paid(&query, &window), int(0));
    }
}

/// FR-204-AC-27: `steps` from `phase = 0` within 11 is censored: 0.
#[test]
#[trace("FR-204-AC-27")]
fn checker_send_steps_within_eleven_censored() {
    let query = steps(11, 5);
    let (first, events) = send(10, |phase| ab(phase == 0, phase == 2));
    assert_eq!(paid(&query, &run(&query, first, &events)), int(0));
}

/// FR-204-AC-28's time-locked rows: the zero-delay `retry` loop after
/// `send` locks at `w = 2`: 0 over `[0, 5]`, 1 over `[0, 1]` (complete
/// before the lock), and the active `steps` measure is censored (0). The
/// clipped amount closes the loop on one state.
#[test]
#[trace("FR-204-AC-28")]
fn checker_reads_the_zeno_retry_as_a_time_lock() {
    let read = |phase: u8| at(phase == 0);
    let mut events = vec![Event::Wait(2), Event::Fire(1, read(1))];
    events.extend([Event::Fire(0, read(1)); 3]);
    let early = fraction(5, true);
    let window = run(&early, read(0), &events);
    assert_eq!(
        with_check(|check| early.payoff(&window, check).unwrap()),
        None
    );
    assert_eq!(
        with_check(|check| early.locked(&window, check).unwrap()),
        Payoff::Value(int(0))
    );
    let done = fraction(1, true);
    let window = run(&done, read(0), &events);
    assert_eq!(
        with_check(|check| done.locked(&window, check).unwrap()),
        Payoff::Value(int(1))
    );

    let query = steps(5, 2);
    let read = |phase: u8| ab(phase == 0, phase == 2);
    let mut window = run(&query, read(0), &[Event::Wait(2), Event::Fire(1, read(1))]);
    let mut seen = Vec::new();
    for _ in 0..4 {
        window = fire_window(&query, &window, 0, read(1));
        seen.push(window.clone());
    }
    assert_eq!(seen[2], seen[3]);
    assert_eq!(
        with_check(|check| query.locked(&window, check).unwrap()),
        Payoff::Value(int(0))
    );
}

/// FR-204-AC-28's tie at 2 ms: `reply` first (`k = 0`) or `retry` then
/// `reply` (`k = 1`), each order one edge, no cycle. `3/4` in both orders
/// at retry cost 0; `steps <= 2` pays 1 only at `k = 0`; with retry cost
/// 1 the orders give `3/4` and `4/5` (even mean `31/40`).
#[test]
#[trace("FR-204-AC-28")]
fn checker_send_tied_zero_delay_rows() {
    let walk = |query: &WindowQuery, read: &dyn Fn(u8) -> Observed, cost: i64, k: i64| {
        let mut events = vec![Event::Wait(2), Event::Fire(1, read(1))];
        events.extend((0..k).map(|_| Event::Fire(cost, read(1))));
        events.extend([Event::Fire(3, read(2)), Event::Tail]);
        run(query, read(0), &events)
    };
    let query = fraction(5, true);
    let p = |phase: u8| at(phase == 1);
    for k in 0..2 {
        assert_eq!(paid(&query, &walk(&query, &p, 0, k)), ratio(3, 4));
        assert_eq!(paid(&query, &walk(&query, &p, 1, k)), ratio(k + 3, k + 4));
    }
    let query = steps(5, 2);
    let interval = |phase: u8| ab(phase == 0, phase == 2);
    assert_eq!(paid(&query, &walk(&query, &interval, 0, 0)), int(1));
    for k in 1..2 {
        assert_eq!(paid(&query, &walk(&query, &interval, 0, k)), int(0));
    }
}

/// FSpec FR-407-AC-28: the window `[0, 1]` of a first position left at
/// 2 with reward 0 weighs 0 in total and has no value weighted; it is 1
/// unweighted. FR-204-AC-28's zero-weight row is this run.
#[test]
#[trace("FSpec-FR-407-AC-28", "FR-204-AC-28")]
fn checker_leaves_a_zero_weight_window_undefined() {
    let events = [Event::Wait(2), Event::Fire(0, at(false))];
    let weighted = fraction(1, true);
    let window = run(&weighted, at(true), &events);
    assert_eq!(
        with_check(|check| weighted.payoff(&window, check).unwrap()),
        Some(Payoff::Undefined)
    );
    let unweighted = fraction(1, false);
    assert_eq!(
        paid(&unweighted, &run(&unweighted, at(true), &events)),
        int(1)
    );
}

/// FSpec FR-421 "Time-window measures": the `Send` window `[0, 5]` ends at
/// 5 ms, the fraction stays collecting until `reply` leaves the position
/// stamped 2 ms at 12 ms, then is complete at `3/4`.
#[test]
#[trace("FSpec-FR-421-AC-15")]
fn checker_collects_until_the_last_position_is_left() {
    let query = fraction(5, true);
    let open = run(
        &query,
        at(false),
        &[Event::Wait(2), Event::Fire(1, at(true)), Event::Wait(10)],
    );
    assert_eq!(open.w, 6);
    assert_eq!(
        with_check(|check| query.payoff(&open, check).unwrap()),
        None
    );
    let closed = fire_window(&query, &open, 3, at(false));
    assert!(matches!(closed.monitor, Monitor::Closed { .. }));
    assert_eq!(paid(&query, &closed), ratio(3, 4));
}

/// A delay from `w = 0` past `H` with no step fixes an unweighted
/// window's positions, so it is closed there at `1/1`; a weighted window
/// stays collecting until the step leaving position 0 weighs it.
#[test]
#[trace("FSpec-FR-421-AC-15")]
fn checker_closes_only_an_unweighted_fraction_on_a_delay_past_the_window() {
    let unweighted = fraction(5, false);
    let window = run(&unweighted, at(true), &[Event::Wait(6)]);
    assert_eq!(window.w, 6);
    assert!(matches!(window.monitor, Monitor::Closed { .. }));
    assert_eq!(paid(&unweighted, &window), int(1));

    let weighted = fraction(5, true);
    let open = run(&weighted, at(true), &[Event::Wait(6)]);
    assert_eq!(open.w, 6);
    assert_eq!(
        with_check(|check| weighted.payoff(&open, check).unwrap()),
        None
    );
    assert_eq!(
        paid(
            &weighted,
            &with_check(|check| weighted.fire(&open, &int(2), at(false), check).unwrap()),
        ),
        int(1)
    );
}

/// A compared fraction pays its comparison; a time-lock before the window
/// completes compares the value 0.
#[test]
#[trace("FSpec-FR-407-AC-27")]
fn checker_pays_a_compared_fraction() {
    let query = WindowQuery {
        horizon: 5,
        kind: WindowKind::Fraction {
            weight: FractionWeight::Reward,
            compare: Some(Bound::AtMost(ratio(1, 4))),
        },
    };
    let (first, events) = send(10, |phase| at(phase == 1));
    assert_eq!(paid(&query, &run(&query, first, &events)), int(0));
    let early = run(
        &query,
        at(true),
        &[Event::Wait(2), Event::Fire(1, at(false))],
    );
    assert_eq!(
        with_check(|check| query.locked(&early, check).unwrap()),
        Payoff::Value(int(1))
    );
}

/// FR-921-AC-5 by hand for B-10's locked-window entries: a waiting
/// measure locked pays 0, a counting one is censored (`<= 5` pays 0,
/// `>= 5` pays 1), and a fraction collecting below its horizon pays 0.
#[test]
#[trace("FR-921-AC-5")]
fn checker_reads_each_locked_window_entry_as_stated_by_hand() {
    assert_eq!(LOCKED_WINDOW_MEASURE.len(), 3);
    let at_most = steps(5, 5);
    let at_least = WindowQuery {
        horizon: 5,
        kind: WindowKind::Steps(MeasureComparison::Ge, int(5)),
    };
    let waiting = start_window(&at_most, ab(false, false));
    assert_eq!(
        with_check(|check| at_most.locked(&waiting, check).unwrap()),
        Payoff::Value(int(0))
    );
    assert_eq!(
        with_check(|check| at_least.locked(&waiting, check).unwrap()),
        Payoff::Value(int(0))
    );
    let counting = start_window(&at_most, ab(true, false));
    assert_eq!(
        with_check(|check| at_most.locked(&counting, check).unwrap()),
        Payoff::Value(int(0))
    );
    assert_eq!(
        with_check(|check| at_least.locked(&counting, check).unwrap()),
        Payoff::Value(int(1))
    );
    let weighted = fraction(5, true);
    let collecting = run(
        &weighted,
        at(true),
        &[Event::Wait(2), Event::Fire(1, at(true))],
    );
    assert_eq!(
        with_check(|check| weighted.locked(&collecting, check).unwrap()),
        Payoff::Value(int(0))
    );
}

/// The clock caps at `H + 1` and is frozen once the measure is decided.
#[test]
#[trace("FR-204-AC-27")]
fn checker_window_clock_caps_and_freezes() {
    let query = steps(3, 5);
    let window = wait_window(&query, &start_window(&query, ab(false, false)), 10);
    assert_eq!((window.w, &window.monitor), (4, &Monitor::Unactivated));
    assert_eq!(wait_window(&query, &window, 1).w, 4);
}

/// One fixture state: its key, terminal verdict and probabilistic choices.
type FixtureState = (
    ProbabilityProductKey,
    Option<bool>,
    Vec<Vec<(ProbabilityProductKey, Rational)>>,
);

fn graph_of(states: Vec<FixtureState>) -> CheckerGraph {
    let initial = states[0].0.clone();
    CheckerGraph {
        initial_states: vec![initial.clone()],
        initial,
        states: states
            .into_iter()
            .map(|(key, terminal, choices)| {
                (
                    key,
                    CheckerState {
                        terminal,
                        choices: choices
                            .into_iter()
                            .map(|edges| {
                                edges
                                    .into_iter()
                                    .map(|(target, probability)| {
                                        crate::probability_certificate::ProbabilityEdge {
                                            target,
                                            probability,
                                        }
                                    })
                                    .collect()
                            })
                            .collect(),
                    },
                )
            })
            .collect(),
        scheduler_actions: BTreeMap::new(),
        actions_by_state: None,
    }
}

/// TC-709, FR-204-AC-57: the checker reconstructs one
/// shared waiting choice and accepts both post-value extrema with their
/// proper ranks; its rejections are
/// `reset_checker_rejects_each_forged_reset_part`.
#[trace("FR-204-AC-57")]
#[test]
fn reset_checker_verifies_shared_choice_extrema_and_proper_ranks() {
    let key = |byte: u8| ProbabilityProductKey::from_canonical_bytes(vec![byte]);
    let initial = key(0);
    let row = key(1);
    let zero_root = key(2);
    let one_root = key(3);
    let graph = || {
        graph_of(vec![
            (
                initial.clone(),
                None,
                vec![vec![(initial.clone(), int(1))], vec![(row.clone(), int(1))]],
            ),
            (
                row.clone(),
                None,
                vec![
                    vec![(zero_root.clone(), int(1))],
                    vec![(one_root.clone(), int(1))],
                ],
            ),
            (zero_root.clone(), Some(true), Vec::new()),
            (one_root.clone(), Some(true), Vec::new()),
        ])
    };
    let activation_values = BTreeMap::from([
        (zero_root.clone(), ratio(0, 1)),
        (one_root.clone(), ratio(1, 1)),
    ]);
    let action_bytes = crate::ProductAction::TerminalStutter
        .to_bytes()
        .expect("a canonical non-reset action");
    let check = |objective, value: Rational, choice| {
        let value_rows = vec![
            ExactProbabilityValue {
                state: initial.clone(),
                value: value.fixture_copy(),
            },
            ExactProbabilityValue {
                state: zero_root.clone(),
                value: ratio(0, 1),
            },
            ExactProbabilityValue {
                state: one_root.clone(),
                value: ratio(1, 1),
            },
            ExactProbabilityValue {
                state: row.clone(),
                value: if objective == ProbabilityObjective::Minimum {
                    ratio(0, 1)
                } else {
                    ratio(1, 1)
                },
            },
        ];
        let policies = BTreeMap::from([
            (initial.clone(), (1, action_bytes.clone())),
            (row.clone(), (choice, action_bytes.clone())),
        ]);
        let ranks = BTreeMap::from([(initial.clone(), 2_u64), (row.clone(), 1_u64)]);
        assert_eq!(
            (super::super::check_window_reset(
                graph(),
                &activation_values,
                Some(&value),
                &value_rows,
                &policies,
                &ranks,
                objective,
                meter(),
                &Cancel::new(),
            ))
            .unwrap(),
            Some(value)
        );
    };
    check(ProbabilityObjective::Minimum, ratio(0, 1), 0);
    check(ProbabilityObjective::Maximum, ratio(1, 1), 1);
}

/// FR-204-AC-57: the reset checker refuses every forged part of the
/// `Choice` reset process: a forged initial value, a non-optimal selected
/// choice, the waiting self-loop selected at an equal rank, rank 0, and a
/// value row off the graph. Each is `Malformed`; the honest inputs pass.
#[trace("FR-204-AC-57")]
#[test]
fn reset_checker_rejects_each_forged_reset_part() {
    let key = |byte: u8| ProbabilityProductKey::from_canonical_bytes(vec![byte]);
    let (initial, row, zero_root, one_root) = (key(0), key(1), key(2), key(3));
    let graph = || {
        graph_of(vec![
            (
                initial.clone(),
                None,
                vec![vec![(initial.clone(), int(1))], vec![(row.clone(), int(1))]],
            ),
            (
                row.clone(),
                None,
                vec![
                    vec![(zero_root.clone(), int(1))],
                    vec![(one_root.clone(), int(1))],
                ],
            ),
            (zero_root.clone(), Some(true), Vec::new()),
            (one_root.clone(), Some(true), Vec::new()),
        ])
    };
    let activation_values = BTreeMap::from([
        (zero_root.clone(), ratio(0, 1)),
        (one_root.clone(), ratio(1, 1)),
    ]);
    let action_bytes = crate::ProductAction::TerminalStutter
        .to_bytes()
        .expect("a canonical non-reset action");
    // The minimum process: the initial state moves to `row` (choice 1) and
    // `row` takes the zero root (choice 0); the initial value is 0.
    let attempt = |initial_value: Rational,
                   initial_choice: u32,
                   row_choice: u32,
                   row_value: Rational,
                   initial_rank: u64,
                   extra_row: bool| {
        let mut value_rows = vec![
            ExactProbabilityValue {
                state: initial.clone(),
                value: initial_value.fixture_copy(),
            },
            ExactProbabilityValue {
                state: zero_root.clone(),
                value: ratio(0, 1),
            },
            ExactProbabilityValue {
                state: one_root.clone(),
                value: ratio(1, 1),
            },
            ExactProbabilityValue {
                state: row.clone(),
                value: row_value,
            },
        ];
        if extra_row {
            value_rows.push(ExactProbabilityValue {
                state: key(9),
                value: ratio(0, 1),
            });
        }
        let policies = BTreeMap::from([
            (initial.clone(), (initial_choice, action_bytes.clone())),
            (row.clone(), (row_choice, action_bytes.clone())),
        ]);
        let ranks = BTreeMap::from([(initial.clone(), initial_rank), (row.clone(), 1_u64)]);
        super::super::check_window_reset(
            graph(),
            &activation_values,
            Some(&initial_value),
            &value_rows,
            &policies,
            &ranks,
            ProbabilityObjective::Minimum,
            meter(),
            &Cancel::new(),
        )
    };
    assert_eq!(
        (attempt(ratio(0, 1), 1, 0, ratio(0, 1), 2, false)).unwrap(),
        Some(ratio(0, 1))
    );
    // A forged initial value.
    assert!(matches!(
        attempt(ratio(1, 2), 1, 0, ratio(0, 1), 2, false),
        Err(ProbabilityDocumentError::Malformed)
    ));
    // A non-optimal selected choice: `row` takes the one root.
    assert!(matches!(
        attempt(ratio(0, 1), 1, 1, ratio(0, 1), 2, false),
        Err(ProbabilityDocumentError::Malformed)
    ));
    // A forged `row` value that no choice reaches as a minimum.
    assert!(matches!(
        attempt(ratio(1, 1), 1, 1, ratio(1, 1), 2, false),
        Err(ProbabilityDocumentError::Malformed)
    ));
    // The waiting self-loop selected at an equal rank makes no progress.
    assert!(matches!(
        attempt(ratio(0, 1), 0, 0, ratio(0, 1), 2, false),
        Err(ProbabilityDocumentError::Malformed)
    ));
    // Rank 0 on a non-terminal state.
    assert!(matches!(
        attempt(ratio(0, 1), 1, 0, ratio(0, 1), 0, false),
        Err(ProbabilityDocumentError::Malformed)
    ));
    // A value row that names no state of the graph.
    assert!(matches!(
        attempt(ratio(0, 1), 1, 0, ratio(0, 1), 2, true),
        Err(ProbabilityDocumentError::Malformed)
    ));
}

/// A fresh check that lives for the whole test process, so the call sites can
/// pass it inline.
fn meter() -> &'static ProbabilityCheck<'static> {
    let limits = crate::probability_certificate::document::tests::limits();
    let bounds: &'static ProbabilityBounds =
        Box::leak(Box::new(ProbabilityBounds::new(&limits, &Cancel::new())));
    Box::leak(Box::new(ProbabilityCheck::start(bounds)))
}

/// FR-921-AC-22: a two-state class with no terminal is not absorbing and
/// the window check refuses it; a leaky self-loop that exits to a
/// terminal, and a chain, are absorbing.
#[test]
#[trace("TC-2490", "FR-921-AC-22")]
fn checker_refuses_a_graph_that_is_not_absorbing() {
    let key = |byte: u8| ProbabilityProductKey::from_canonical_bytes(vec![byte]);
    let closed = graph_of(vec![
        (key(0), None, vec![vec![(key(1), int(1))]]),
        (key(1), None, vec![vec![(key(0), int(1))]]),
    ]);
    assert!(!(absorbing(&closed, meter(), &Cancel::new())).unwrap());
    let leaky = graph_of(vec![
        (
            key(0),
            None,
            vec![vec![(key(0), ratio(1, 2)), (key(1), ratio(1, 2))]],
        ),
        (key(1), Some(true), Vec::new()),
    ]);
    assert!((absorbing(&leaky, meter(), &Cancel::new())).unwrap());
    // A choice that stays in a closed pair keeps its state out, though
    // another choice exits.
    let partly = graph_of(vec![
        (
            key(0),
            None,
            vec![vec![(key(1), int(1))], vec![(key(2), int(1))]],
        ),
        (key(1), None, vec![vec![(key(0), int(1))]]),
        (key(2), Some(false), Vec::new()),
    ]);
    assert!(!(absorbing(&partly, meter(), &Cancel::new())).unwrap());
}

/// FR-921-AC-22: a member of a zero-time end component with no exit is
/// made terminal with its recorded time-lock value; with no value the
/// checker derived, the lock pre-pass refuses.
#[test]
#[trace("TC-2490", "FR-921-AC-22")]
fn checker_lock_pre_pass_needs_a_derived_value() {
    let locked = crate::digital_probability_product_key(crate::DigitalProductKeyInput {
        binding: None,
        discrete: serde_json::json!([]),
        unit: serde_json::json!("second"),
        scale: 1,
        clocks: Vec::new(),
        deadline: None,
        tail: crate::DigitalTail::Running,
        monitor: Some(serde_json::json!(["fraction", null, "collecting"]).into()),
        accumulator: None,
        pending: None,
        elapsed: None,
        window: Some((5, 2)),
    })
    .expect("a window key");
    let graph = || {
        graph_of(vec![(
            locked.clone(),
            None,
            vec![vec![(locked.clone(), int(1))]],
        )])
    };
    let watch = WindowWatch {
        query: Rc::new(fraction(5, true)),
        from: None,
        until: None,
        holds: None,
        reward_name: None,
        reward: None,
        guard: None,
        instance: RefCell::new(None),
        undefined: RefCell::new(BTreeSet::new()),
        open: RefCell::new(BTreeMap::new()),
    };
    let mut terminals = BTreeMap::new();
    assert!(matches!(
        with_check(|check| lock_closed_zero_time_classes(
            &mut graph(),
            &watch,
            &mut terminals,
            &Cancel::new(),
            &mut GraphWork::unmetered(check),
        )),
        Err(ProbabilityDocumentError::Unsupported)
    ));
    watch
        .open
        .borrow_mut()
        .insert(locked.clone(), Payoff::Value(int(0)));
    let mut rebuilt = graph();
    with_check(|check| {
        lock_closed_zero_time_classes(
            &mut rebuilt,
            &watch,
            &mut terminals,
            &Cancel::new(),
            &mut GraphWork::unmetered(check),
        )
    })
    .expect("the lock is valued");
    assert_eq!(rebuilt.states[&locked].terminal, Some(false));
    assert!(rebuilt.states[&locked].choices.is_empty());
    assert_eq!(terminals.get(&locked), Some(&(int(0), false)));
}
