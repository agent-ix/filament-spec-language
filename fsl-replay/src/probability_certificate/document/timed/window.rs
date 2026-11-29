// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's own monitor of a time-window measure (FR-921 "Re-derived by
//! the checker", item 6; FR-920's monitor rules).
//!
//! A `steps` or `accumulate` measure within a time horizon, or a `fraction`
//! over `[0, h]`, is read `on origin` against a window clock that starts at 0
//! at position 0, grows with every delay up to `H + 1`, is reset by no step
//! and is frozen once the measure is decided. A discrete post-state reached
//! while the clock is at most `H` is a window position; a delay reads none.
//!
//! The checker derives the window clock, window membership, phase, amount or
//! sums, completion, censoring, the value of a time-locked state and the
//! terminal payoff from its own readings here. It names no shared monitor or
//! accumulator type, and EN-5 does not call this code.
//!
//! [`WindowQuery::locked`] values a state only once the lock pre-pass has
//! found it in a zero-time end component with no exit. That search reads
//! zero-time edges through `timed_axes::edge_is_zero_time`, and it is sound
//! for window products only because `timed_axes`' `shape()` reads the
//! `["window", H, w]` slot as a time axis: with every model clock at its
//! cap, a delay that advances only `w` would otherwise read as zero-time,
//! and a positive-time closed class would be made a time-lock, valued, and
//! then pass the absorption search. The absorption search does not make up
//! for that reading; the `timed_axes` window-slot unit tests guard it.
#![cfg_attr(not(test), allow(dead_code))]

use filament_exact::{Integer, Rational};
use fsl_semantics::check::Bound;
use ix_trace_rs::implements;

/// The window query of a checked claim.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct WindowQuery {
    /// The scaled horizon `H`.
    pub(super) horizon: u64,
    /// The measure.
    pub(super) kind: WindowKind,
}

/// The measure a window query reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum WindowKind {
    /// `steps from holds(A) until holds(B) within h`, compared `op c`.
    Steps(Bound),
    /// `accumulate R from holds(A) until holds(B) within h`, compared `op c`.
    Accumulate(Bound),
    /// `fraction holds(P) over [0, h]`.
    Fraction {
        /// `weighted by R` when true; one per window position otherwise.
        weighted: bool,
        /// `Some(op θ')` for `probability [fraction ... op θ']`, `None` for
        /// `mean of (fraction ...)`.
        compare: Option<Bound>,
    },
}

/// The checker's readings at one position: `A`, `B` and `P`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Observed {
    pub(super) a: bool,
    pub(super) b: bool,
    pub(super) p: bool,
}

/// An amount since activation: `None` for every amount above `c`.
type Count = Option<Rational>;

/// The measure part of the checker's window state.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Monitor {
    /// `A` has held at no window position.
    Waiting,
    /// Activated and still open.
    Counting(Count),
    /// `B` held at a window position after activation.
    Reached(Count),
    /// The window ended while counting.
    Censored,
    /// The window ended before activation.
    Unactivated,
    /// A fraction still reading or weighing positions; `here` is `P` at the
    /// current position, `t` and `total` the sums so far.
    Collecting {
        here: bool,
        t: Rational,
        total: Rational,
    },
    /// A fraction whose window is complete.
    Closed { t: Rational, total: Rational },
}

/// The checker's window state: the window clock and the monitor.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Window {
    pub(super) w: u64,
    pub(super) monitor: Monitor,
}

/// The terminal payoff the checker derives for a decided window state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Payoff {
    Value(Rational),
    /// A complete fraction of total weight 0.
    Undefined,
}

fn int(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

fn truth(value: bool) -> Rational {
    int(i64::from(value))
}

fn satisfies(value: &Rational, bound: &Bound) -> bool {
    match bound {
        Bound::AtMost(c) => value <= c,
        Bound::AtLeast(c) => value >= c,
    }
}

impl Window {
    fn open(&self) -> bool {
        matches!(
            self.monitor,
            Monitor::Waiting | Monitor::Counting(_) | Monitor::Collecting { .. }
        )
    }

    /// The window has ended with the measure open: close it as FR-920 does.
    fn end(&mut self) {
        self.monitor = match std::mem::replace(&mut self.monitor, Monitor::Unactivated) {
            Monitor::Waiting => Monitor::Unactivated,
            Monitor::Counting(_) => Monitor::Censored,
            Monitor::Collecting { t, total, .. } => Monitor::Closed { t, total },
            decided => decided,
        };
    }
}

impl WindowQuery {
    fn cap(&self) -> u64 {
        self.horizon.saturating_add(1)
    }

    fn threshold(&self) -> Option<&Rational> {
        match &self.kind {
            WindowKind::Steps(Bound::AtMost(c) | Bound::AtLeast(c))
            | WindowKind::Accumulate(Bound::AtMost(c) | Bound::AtLeast(c)) => Some(c),
            WindowKind::Fraction { .. } => None,
        }
    }

    /// The interval measure's monitor on reading `seen` at a window position.
    fn read_interval(monitor: Monitor, seen: Observed) -> Monitor {
        match monitor {
            Monitor::Waiting if seen.a && seen.b => Monitor::Reached(Some(int(0))),
            Monitor::Waiting if seen.a => Monitor::Counting(Some(int(0))),
            Monitor::Counting(count) if seen.b => Monitor::Reached(count),
            other => other,
        }
    }

    /// Position 0, at window clock 0.
    pub(super) fn initial(&self, seen: Observed) -> Window {
        let monitor = match &self.kind {
            WindowKind::Steps(_) | WindowKind::Accumulate(_) => {
                Self::read_interval(Monitor::Waiting, seen)
            }
            WindowKind::Fraction { weighted: true, .. } => Monitor::Collecting {
                here: seen.p,
                t: int(0),
                total: int(0),
            },
            WindowKind::Fraction {
                weighted: false, ..
            } => Monitor::Collecting {
                here: seen.p,
                t: truth(seen.p),
                total: int(1),
            },
        };
        Window { w: 0, monitor }
    }

    /// A delay of `units`: it advances the clock of an open measure and reads
    /// no position. Past `H` it ends the window of an interval measure and of
    /// an unweighted fraction, whose positions are then all read; a weighted
    /// fraction waits for the step that leaves its last window position.
    pub(super) fn advance(&self, window: &Window, units: u64) -> Window {
        let mut next = window.clone();
        if !next.open() {
            return next;
        }
        next.w = next.w.saturating_add(units).min(self.cap());
        let awaits_leaving_step = matches!(
            (&self.kind, &next.monitor),
            (
                WindowKind::Fraction { weighted: true, .. },
                Monitor::Collecting { .. }
            )
        );
        if next.w > self.horizon && !awaits_leaving_step {
            next.end();
        }
        next
    }

    /// A discrete step of reward `reward` to a post-state read as `seen`.
    pub(super) fn fire(&self, window: &Window, reward: &Rational, seen: Observed) -> Window {
        let mut next = window.clone();
        if !next.open() {
            return next;
        }
        let inside = next.w <= self.horizon;
        next.monitor = match (&self.kind, next.monitor) {
            (WindowKind::Fraction { weighted, .. }, Monitor::Collecting { here, t, total }) => {
                let (t, total) = if *weighted {
                    let t = if here { t.add(reward) } else { t };
                    (t, total.add(reward))
                } else if inside {
                    (t.add(&truth(seen.p)), total.add(&int(1)))
                } else {
                    (t, total)
                };
                if inside {
                    Monitor::Collecting {
                        here: seen.p,
                        t,
                        total,
                    }
                } else {
                    Monitor::Closed { t, total }
                }
            }
            (kind, Monitor::Counting(count)) => {
                let grown = count.and_then(|amount| {
                    let amount = match kind {
                        WindowKind::Steps(_) => amount.add(&int(1)),
                        _ => amount.add(reward),
                    };
                    match self.threshold() {
                        Some(c) if &amount <= c => Some(amount),
                        _ => None,
                    }
                });
                if inside {
                    Self::read_interval(Monitor::Counting(grown), seen)
                } else {
                    Monitor::Censored
                }
            }
            (_, Monitor::Waiting) if !inside => Monitor::Unactivated,
            (_, monitor) if inside => Self::read_interval(monitor, seen),
            (_, monitor) => monitor,
        };
        next
    }

    /// Entry into the idle tail, whose stutters repeat the quiescent state:
    /// an open interval measure's window ends with it open, and a weighted
    /// fraction is complete, every later position weighing 0. An unweighted
    /// fraction reads each stutter as a position through [`Self::fire`].
    pub(super) fn tail(&self, window: &Window) -> Window {
        let mut next = window.clone();
        let unweighted = matches!(
            self.kind,
            WindowKind::Fraction {
                weighted: false,
                ..
            }
        );
        if next.open() && !unweighted {
            next.end();
        }
        next
    }

    /// The payoff of a decided state; `None` while the measure is open.
    pub(super) fn payoff(&self, window: &Window) -> Option<Payoff> {
        match (&self.kind, &window.monitor) {
            (_, Monitor::Waiting | Monitor::Counting(_) | Monitor::Collecting { .. }) => None,
            (_, Monitor::Unactivated) => Some(Payoff::Value(int(0))),
            (WindowKind::Steps(bound) | WindowKind::Accumulate(bound), Monitor::Censored)
            | (WindowKind::Steps(bound) | WindowKind::Accumulate(bound), Monitor::Reached(None)) => {
                Some(Payoff::Value(truth(matches!(bound, Bound::AtLeast(_)))))
            }
            (
                WindowKind::Steps(bound) | WindowKind::Accumulate(bound),
                Monitor::Reached(Some(amount)),
            ) => Some(Payoff::Value(truth(satisfies(amount, bound)))),
            (WindowKind::Fraction { compare, .. }, Monitor::Closed { t, total }) => {
                Some(match t.div(total) {
                    None => Payoff::Undefined,
                    Some(value) => Payoff::Value(Self::fraction_value(compare.as_ref(), value)),
                })
            }
            (WindowKind::Fraction { .. }, Monitor::Censored | Monitor::Reached(_))
            | (WindowKind::Steps(_) | WindowKind::Accumulate(_), Monitor::Closed { .. }) => {
                Some(Payoff::Value(int(0)))
            }
        }
    }

    fn fraction_value(compare: Option<&Bound>, value: Rational) -> Rational {
        match compare {
            Some(bound) => truth(satisfies(&value, bound)),
            None => value,
        }
    }

    /// The value of a time-locked state, from its own clock and monitor
    /// (FSpec FR-416 "How claims read a time-lock", FSpec FR-407 "Fraction"):
    /// waiting is not activated, counting is censored; a collecting fraction
    /// counts 0 when its clock is below `H`, and at `w >= H` its window
    /// completes at the time-lock with the sums it has.
    #[implements("FSpec-FR-407-AC-27")]
    pub(super) fn locked(&self, window: &Window) -> Payoff {
        if let (WindowKind::Fraction { compare, .. }, Monitor::Collecting { .. }) =
            (&self.kind, &window.monitor)
        {
            if window.w < self.horizon {
                return Payoff::Value(Self::fraction_value(compare.as_ref(), int(0)));
            }
        }
        let mut ended = window.clone();
        ended.end();
        self.payoff(&ended).unwrap_or(Payoff::Value(int(0)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator))
            .expect("nonzero denominator")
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

    #[derive(Clone, Copy)]
    enum Event {
        Wait(u64),
        Fire(i64, Observed),
        Tail,
    }

    fn run(query: &WindowQuery, first: Observed, events: &[Event]) -> Window {
        events
            .iter()
            .fold(query.initial(first), |window, event| match *event {
                Event::Wait(units) => query.advance(&window, units),
                Event::Fire(reward, seen) => query.fire(&window, &int(reward), seen),
                Event::Tail => query.tail(&window),
            })
    }

    fn fraction(horizon: u64, weighted: bool) -> WindowQuery {
        WindowQuery {
            horizon,
            kind: WindowKind::Fraction {
                weighted,
                compare: None,
            },
        }
    }

    fn steps(horizon: u64, c: i64) -> WindowQuery {
        WindowQuery {
            horizon,
            kind: WindowKind::Steps(Bound::AtMost(int(c))),
        }
    }

    fn accumulate(horizon: u64, c: i64) -> WindowQuery {
        WindowQuery {
            horizon,
            kind: WindowKind::Accumulate(Bound::AtMost(int(c))),
        }
    }

    fn paid(query: &WindowQuery, window: &Window) -> Rational {
        match query.payoff(window) {
            Some(Payoff::Value(value)) => value,
            other => panic!("expected a decided value, got {other:?}"),
        }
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
                query.locked(&window),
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
    #[trace("FSpec-FR-407-AC-21")]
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
        assert_eq!(window.monitor, Monitor::Reached(Some(int(2))));
        let window = run(&accumulate(5, 9), b_third[0], &events(b_third));
        assert_eq!(window.monitor, Monitor::Reached(Some(int(4))));
        let b_fourth = [
            ab(true, false),
            ab(false, false),
            ab(false, false),
            ab(false, true),
        ];
        for query in [steps(5, 9), accumulate(5, 9)] {
            assert_eq!(
                run(&query, b_fourth[0], &events(b_fourth)).monitor,
                Monitor::Censored
            );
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
        assert_eq!(censored.monitor, Monitor::Censored);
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
        for (reply, horizon, expected) in
            [(10, 5, ratio(3, 4)), (10, 1, int(0)), (3, 5, ratio(3, 4))]
        {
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
            assert_eq!(window.monitor, Monitor::Censored);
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
        assert_eq!(early.payoff(&window), None);
        assert_eq!(early.locked(&window), Payoff::Value(int(0)));
        let done = fraction(1, true);
        let window = run(&done, read(0), &events);
        assert_eq!(done.locked(&window), Payoff::Value(int(1)));

        let query = steps(5, 2);
        let read = |phase: u8| ab(phase == 0, phase == 2);
        let mut window = run(&query, read(0), &[Event::Wait(2), Event::Fire(1, read(1))]);
        let mut seen = Vec::new();
        for _ in 0..4 {
            window = query.fire(&window, &int(0), read(1));
            seen.push(window.clone());
        }
        assert_eq!(seen[2], seen[3]);
        assert_eq!(query.locked(&window), Payoff::Value(int(0)));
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
        assert_eq!(weighted.payoff(&window), Some(Payoff::Undefined));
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
        assert_eq!(query.payoff(&open), None);
        let closed = query.fire(&open, &int(3), at(false));
        assert!(matches!(closed.monitor, Monitor::Closed { .. }));
        assert_eq!(paid(&query, &closed), ratio(3, 4));
    }

    /// A delay from `w = 0` past `H` with no step fixes an unweighted
    /// window's positions, so it is closed there at `1/1`; a weighted window
    /// stays collecting until the step leaving position 0 weighs it.
    #[test]
    #[trace("FSpec-FR-407-AC-21", "FSpec-FR-421-AC-15")]
    fn checker_closes_only_an_unweighted_fraction_on_a_delay_past_the_window() {
        let unweighted = fraction(5, false);
        let window = run(&unweighted, at(true), &[Event::Wait(6)]);
        assert_eq!(window.w, 6);
        assert!(matches!(window.monitor, Monitor::Closed { .. }));
        assert_eq!(paid(&unweighted, &window), int(1));

        let weighted = fraction(5, true);
        let open = run(&weighted, at(true), &[Event::Wait(6)]);
        assert_eq!(open.w, 6);
        assert_eq!(weighted.payoff(&open), None);
        assert_eq!(
            paid(&weighted, &weighted.fire(&open, &int(2), at(false))),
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
                weighted: true,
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
        assert_eq!(query.locked(&early), Payoff::Value(int(1)));
    }

    /// The clock caps at `H + 1` and is frozen once the measure is decided.
    #[test]
    #[trace("FR-204-AC-27")]
    fn checker_window_clock_caps_and_freezes() {
        let query = steps(3, 5);
        let window = query.advance(&query.initial(ab(false, false)), 10);
        assert_eq!((window.w, &window.monitor), (4, &Monitor::Unactivated));
        assert_eq!(query.advance(&window, 1).w, 4);
    }
}
