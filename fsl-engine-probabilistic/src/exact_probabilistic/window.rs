// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5's monitor of a time-window measure on the digital timed product
//! (FR-204 "Time-window measures", FR-920).
//!
//! The measure is a `steps` or `accumulate` measure within a time horizon `h`,
//! or a `fraction` over `[0, h]`, read `on origin`. Its window clock `w` starts
//! at 0 at position 0, advances with every delay, is reset by no step, is
//! capped at `H + 1` (`H` the scaled horizon) and is frozen once the measure is
//! decided. A discrete post-state reached while `w <= H` is a position of the
//! window; a delay reads no position.
//!
//! The monitor is a state machine over the readings a caller supplies: the
//! predicate truths at each position, each discrete step's reward, each
//! delay in scaled units, idle-tail entry and the valuation of a time-locked
//! state. The checker has its own monitor (FR-921 item 6); the two share no
//! code, so a defect here is not certified.

use super::ProductRefusal;
use filament_exact::{Integer, Meter, Outcome, Rational, RationalArithmetic};
use fsl_eval::simulation::model::{WindowLock, WindowLockValue, LOCKED_WINDOW_MEASURE};
use filament_checked::model::probabilistic::Bound;
use ix_trace_rs::implements;

/// Duration arithmetic spends the original item's scalar and work allowance.
#[implements("FR-196-AC-32", "FR-204-AC-59")]
pub(super) fn duration_arithmetic(
    operation: RationalArithmetic<'_>,
    meter: &mut Meter,
) -> Result<Rational, ProductRefusal> {
    if let Some(cancel) = meter.cancel() {
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(ProductRefusal::Stopped(super::ProductStop::Cancelled(
                cause,
            )));
        }
    }
    let outcome = filament_exact::evaluate_rational_arithmetic(operation, None, meter);
    if let Some(cause) = meter.cancel().and_then(filament_exact::Cancel::tripped) {
        return Err(ProductRefusal::Stopped(super::ProductStop::Cancelled(
            cause,
        )));
    }
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Incomplete(cause) => Err(ProductRefusal::predicate_refused(
            fsl_eval::simulation::model::ClauseOutcome::Incomplete(cause),
        )),
        Outcome::Undefined(_) | Outcome::Refused(_) => Err(ProductRefusal::Internal(
            filament_semantic_value::catalog::InternalFault::new(
                "exact-window-duration",
                "nonnegative-duration-and-positive-scale",
            ),
        )),
    }
}

/// What a time-window measure reads and how its terminal payoff is read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum WindowMeasure {
    /// `probability op θ [steps from holds(A) until holds(B) within h op c]`.
    Steps {
        /// The comparison `op c`.
        bound: Bound,
    },
    /// `probability op θ [accumulate R from holds(A) until holds(B) within h op c]`.
    Accumulate {
        /// The comparison `op c`, in the reward's unit.
        bound: Bound,
    },
    /// `fraction holds(P) over [0, h]`.
    Fraction {
        /// What weighs each window position.
        weight: FractionWeight,
        /// How the fraction's value is paid.
        read: FractionRead,
    },
}

/// What weighs a window position of a fraction (FSpec FR-407 "Fraction").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FractionWeight {
    /// `weighted by R`: the reward of the step that leaves the position, even
    /// when that step lands past the window; a position no step leaves (the
    /// idle tail, a time-lock) weighs 0.
    Reward,
    /// `weighted by delay`: elapsed time held at the last actual position,
    /// clipped to the finite window, not a new position or a reward reading.
    Delay,
    /// No weighting: every window position weighs 1 when it is read.
    Positions,
}

/// How a fraction's value is paid at a terminal state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum FractionRead {
    /// `mean of (fraction ...)`: the value itself.
    Mean,
    /// `probability op θ [fraction ... op θ']`: whether the value meets `op θ'`.
    Compare(Bound),
}

/// The predicates the measure reads at one position.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Reading {
    /// `A` of a `steps` or `accumulate` measure.
    pub(super) from: bool,
    /// `B` of a `steps` or `accumulate` measure.
    pub(super) until: bool,
    /// `P` of a fraction.
    pub(super) holds: bool,
}

/// The phase of a `steps` or `accumulate` measure (FR-920's monitor member).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum IntervalPhase {
    /// `A` has held at no window position yet.
    Inactive,
    /// `A` has held; `B` has not held since.
    Active,
    /// `B` held at a window position after activation.
    Complete,
    /// The window ended, or the run time-locked or entered the idle tail,
    /// while active.
    Censored,
    /// The window ended, or the run entered the idle tail, before activation.
    Unactivated,
}

/// The phase of a fraction (FR-920's monitor member).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum FractionPhase {
    /// The window has positions left to read or weigh.
    Collecting,
    /// Every window position is read and weighed.
    Complete,
}

/// The amount of a `steps` or `accumulate` measure since activation.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Amount {
    /// The exact amount, at most the claim's threshold `c`.
    Exact(Rational),
    /// Every amount above `c`: the one value that keeps the product finite.
    AboveBound,
}

/// The measure part of a window monitor's state.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum WindowControl {
    /// A `steps` or `accumulate` measure.
    Interval {
        /// The phase.
        phase: IntervalPhase,
        /// The amount since activation; 0 before it.
        amount: Amount,
    },
    /// A fraction.
    Fraction {
        /// The phase.
        phase: FractionPhase,
        /// `P` at the current position, which a later step leaves.
        here: bool,
        /// The weighted count `t` of window positions where `P` holds.
        weighted: Rational,
        /// The total weight `T` of the window positions read so far.
        total: Rational,
    },
}

/// The state of a window monitor: the window clock and the measure.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct WindowState {
    /// The scaled horizon `H`.
    pub(super) horizon: u64,
    /// The window clock `w`, at most `H + 1`.
    pub(super) clock: u64,
    /// Whether `clock` counts model positions rather than elapsed units.
    pub(super) positions: bool,
    /// The measure.
    pub(super) control: WindowControl,
}

/// The payoff of a decided window state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum WindowPayoff {
    /// An exact value.
    Value(Rational),
    /// A complete fraction whose window positions weigh 0 in total: a
    /// division by zero (FSpec FR-421 "Time-window measures").
    Undefined,
}

fn zero() -> Rational {
    Rational::from_integer(Integer::from(0_i64))
}

fn one() -> Rational {
    Rational::from_integer(Integer::from(1_i64))
}

fn indicator(holds: bool) -> Rational {
    if holds {
        one()
    } else {
        zero()
    }
}

fn meets(value: &Rational, bound: &Bound) -> bool {
    match bound {
        Bound::AtLeast(threshold) => value >= threshold,
        Bound::AtMost(threshold) => value <= threshold,
    }
}

impl WindowState {
    /// Whether the measure is decided, which freezes the window clock.
    pub(super) fn is_decided(&self) -> bool {
        match &self.control {
            WindowControl::Interval { phase, .. } => {
                !matches!(phase, IntervalPhase::Inactive | IntervalPhase::Active)
            }
            WindowControl::Fraction { phase, .. } => *phase == FractionPhase::Complete,
        }
    }

    fn in_window(&self) -> bool {
        self.clock <= self.horizon
    }
}

impl WindowMeasure {
    /// The monitor at position 0, where the window clock is 0, reading
    /// `at`.
    #[implements("FR-196-AC-32", "FR-204-AC-59")]
    pub(super) fn start(&self, horizon: u64, positions: bool, at: Reading) -> WindowState {
        let control = match self {
            Self::Steps { .. } | Self::Accumulate { .. } => WindowControl::Interval {
                phase: match (at.from, at.until) {
                    (true, true) => IntervalPhase::Complete,
                    (true, false) => IntervalPhase::Active,
                    (false, _) => IntervalPhase::Inactive,
                },
                amount: Amount::Exact(zero()),
            },
            Self::Fraction { weight, .. } => {
                let (weighted, total) = match weight {
                    FractionWeight::Reward | FractionWeight::Delay => (zero(), zero()),
                    FractionWeight::Positions => (indicator(at.holds), one()),
                };
                WindowControl::Fraction {
                    phase: if *weight == FractionWeight::Delay && horizon == 0 {
                        FractionPhase::Complete
                    } else {
                        FractionPhase::Collecting
                    },
                    here: at.holds,
                    weighted,
                    total,
                }
            }
        };
        WindowState {
            horizon,
            clock: 0,
            positions,
            control,
        }
    }

    /// A delay of `units` scaled units. It reads no position; taking the
    /// window clock past `H` ends the window. That decides a `steps` or
    /// `accumulate` measure and an unweighted fraction, whose positions are
    /// then all read. A reward-weighted fraction keeps collecting, because
    /// the step leaving its last window position still weighs it.
    #[implements("FR-196-AC-32", "FR-204-AC-59")]
    pub(super) fn delay(
        &self,
        state: &mut WindowState,
        units: u64,
        meter: &mut Meter,
    ) -> Result<(), ProductRefusal> {
        if state.is_decided() || state.positions {
            return Ok(());
        }
        if let (
            Self::Fraction {
                weight: FractionWeight::Delay,
                ..
            },
            WindowControl::Fraction {
                phase,
                here,
                weighted,
                total,
            },
        ) = (self, &mut state.control)
        {
            let elapsed = units.min(state.horizon.saturating_sub(state.clock));
            let duration = Rational::from_integer(Integer::from(elapsed));
            let next_weighted = if *here {
                duration_arithmetic(RationalArithmetic::Add(weighted, &duration), meter)?
            } else {
                weighted.clone()
            };
            let next_total = duration_arithmetic(RationalArithmetic::Add(total, &duration), meter)?;
            *weighted = next_weighted;
            *total = next_total;
            state.clock = state.clock.saturating_add(elapsed);
            if state.clock == state.horizon {
                *phase = FractionPhase::Complete;
            }
            return Ok(());
        }
        state.clock = state
            .clock
            .saturating_add(units)
            .min(state.horizon.saturating_add(1));
        if !state.in_window() {
            match (self, &mut state.control) {
                (_, WindowControl::Interval { phase, .. }) => *phase = ended(*phase),
                (
                    Self::Fraction {
                        weight: FractionWeight::Positions,
                        ..
                    },
                    WindowControl::Fraction { phase, .. },
                ) => *phase = FractionPhase::Complete,
                (_, WindowControl::Fraction { .. }) => {}
            }
        }
        Ok(())
    }

    /// A discrete step with reward `reward` to a post-state reading `post`,
    /// taken at the current window clock.
    #[implements("FR-196-AC-32", "FR-204-AC-59")]
    pub(super) fn step(&self, state: &mut WindowState, reward: &Rational, post: Reading) {
        if state.is_decided() {
            return;
        }
        let current_in_window = state.in_window();
        if state.positions {
            state.clock = state
                .clock
                .saturating_add(1)
                .min(state.horizon.saturating_add(1));
        }
        let post_in_window = state.in_window();
        match (self, &mut state.control) {
            (
                Self::Steps { bound } | Self::Accumulate { bound },
                WindowControl::Interval { phase, amount },
            ) => {
                if *phase == IntervalPhase::Active {
                    if let Amount::Exact(value) = &*amount {
                        let next = match self {
                            Self::Steps { .. } => value.add(&one()),
                            _ => value.add(reward),
                        };
                        let threshold = match bound {
                            Bound::AtLeast(threshold) | Bound::AtMost(threshold) => threshold,
                        };
                        *amount = if &next > threshold {
                            Amount::AboveBound
                        } else {
                            Amount::Exact(next)
                        };
                    }
                }
                *phase = if !post_in_window {
                    ended(*phase)
                } else {
                    match *phase {
                        IntervalPhase::Active if post.until => IntervalPhase::Complete,
                        IntervalPhase::Inactive if post.from && post.until => {
                            IntervalPhase::Complete
                        }
                        IntervalPhase::Inactive if post.from => IntervalPhase::Active,
                        other => other,
                    }
                };
            }
            (
                Self::Fraction { weight, .. },
                WindowControl::Fraction {
                    phase,
                    here,
                    weighted,
                    total,
                },
            ) => {
                // An elapsed window weighs the step leaving its last position even
                // when the delay already took the clock past `H`; a position-count
                // window weighs only the positions inside it.
                if (!state.positions || current_in_window) && *weight == FractionWeight::Reward {
                    *total = total.add(reward);
                    if *here {
                        *weighted = weighted.add(reward);
                    }
                }
                if post_in_window {
                    *here = post.holds;
                    if *weight == FractionWeight::Positions {
                        *total = total.add(&one());
                        *weighted = weighted.add(&indicator(post.holds));
                    }
                } else {
                    *phase = FractionPhase::Complete;
                }
            }
            (Self::Steps { .. } | Self::Accumulate { .. }, WindowControl::Fraction { .. })
            | (Self::Fraction { .. }, WindowControl::Interval { .. }) => {}
        }
    }

    /// Entry into the idle tail. Its stutters repeat the quiescent state, so a
    /// `steps` or `accumulate` measure that is not decided never sees `B` (or,
    /// while inactive, `A`) again and its window ends as time diverges, and a
    /// reward-weighted fraction is complete: every later position weighs 0.
    /// An unweighted fraction keeps collecting, because each stutter is a
    /// position the caller reads with [`Self::step`].
    #[implements("FR-196-AC-32", "FR-204-AC-59")]
    pub(super) fn enter_tail(
        &self,
        state: &mut WindowState,
        meter: &mut Meter,
    ) -> Result<(), ProductRefusal> {
        if state.is_decided() {
            return Ok(());
        }
        if matches!(
            self,
            Self::Fraction {
                weight: FractionWeight::Delay,
                ..
            }
        ) {
            self.delay(state, state.horizon.saturating_sub(state.clock), meter)?;
            return Ok(());
        }
        match (self, &mut state.control) {
            (_, WindowControl::Interval { phase, .. }) => *phase = ended(*phase),
            (
                Self::Fraction {
                    weight: FractionWeight::Reward,
                    ..
                },
                WindowControl::Fraction { phase, .. },
            ) => *phase = FractionPhase::Complete,
            (_, WindowControl::Fraction { .. }) => {}
        }
        Ok(())
    }

    /// The payoff of a decided state, `None` while the measure is open.
    #[implements("FR-196-AC-32", "FR-204-AC-59")]
    pub(super) fn funded_payoff(
        &self,
        state: &WindowState,
        locked: bool,
        meter: &mut Meter,
    ) -> Result<Option<WindowPayoff>, ProductRefusal> {
        let Self::Fraction {
            weight: FractionWeight::Delay,
            read,
        } = self
        else {
            return Ok(if locked {
                Some(self.locked_payoff(state))
            } else {
                self.payoff(state)
            });
        };
        let early_lock = locked && state.clock < state.horizon;
        if !early_lock && !state.is_decided() {
            return Ok(None);
        }
        let WindowControl::Fraction {
            weighted, total, ..
        } = &state.control
        else {
            return Err(ProductRefusal::Internal(
                filament_semantic_value::catalog::InternalFault::new(
                    "exact-window-duration",
                    "fraction-control",
                ),
            ));
        };
        let value = if early_lock {
            zero()
        } else if total.is_zero() {
            return Ok(Some(WindowPayoff::Undefined));
        } else {
            duration_arithmetic(RationalArithmetic::Divide(weighted, total), meter)?
        };
        let value = match read {
            FractionRead::Mean => value,
            FractionRead::Compare(bound) => {
                let (Bound::AtLeast(threshold) | Bound::AtMost(threshold)) = bound;
                let difference =
                    duration_arithmetic(RationalArithmetic::Subtract(&value, threshold), meter)?;
                indicator(match bound {
                    Bound::AtLeast(_) => !difference.numerator().is_negative(),
                    Bound::AtMost(_) => {
                        difference.numerator().is_negative() || difference.is_zero()
                    }
                })
            }
        };
        Ok(Some(WindowPayoff::Value(value)))
    }

    /// Legacy reward and position readings; Delay production uses funded_payoff.
    pub(super) fn payoff(&self, state: &WindowState) -> Option<WindowPayoff> {
        if !state.is_decided() {
            return None;
        }
        Some(self.settled(state))
    }

    /// The payoff of a time-locked state, read from its own window clock and
    /// monitor (FSpec FR-416 "How claims read a time-lock", FSpec FR-407
    /// "Fraction"): an inactive measure is not activated and an active one
    /// is censored; a collecting fraction counts 0 when the time-lock comes
    /// before its window completes (`w < H`), and otherwise the window
    /// completes at the time-lock with its sums, the locked position
    /// weighing 0 when reward-weighted.
    ///
    /// The value of an open measure is looked up in B-10's
    /// [`LOCKED_WINDOW_MEASURE`], not derived here.
    #[implements("FSpec-FR-407-AC-27")]
    pub(super) fn locked_payoff(&self, state: &WindowState) -> WindowPayoff {
        let lock = match &state.control {
            WindowControl::Interval {
                phase: IntervalPhase::Inactive,
                ..
            } => Some(WindowLock::Inactive),
            WindowControl::Interval {
                phase: IntervalPhase::Active,
                ..
            } => Some(WindowLock::Active),
            WindowControl::Fraction {
                phase: FractionPhase::Collecting,
                ..
            } if state.clock < state.horizon => Some(WindowLock::CollectingBeforeEnd),
            WindowControl::Interval { .. } | WindowControl::Fraction { .. } => None,
        };
        let value = lock.and_then(|lock| {
            LOCKED_WINDOW_MEASURE
                .iter()
                .find(|(entry, _)| *entry == lock)
                .map(|(_, value)| *value)
        });
        let mut locked = state.clone();
        match (value, &mut locked.control) {
            (Some(WindowLockValue::Zero), _) => return self.fraction_payoff(&zero()),
            (Some(WindowLockValue::Unactivated), WindowControl::Interval { phase, .. }) => {
                *phase = IntervalPhase::Unactivated;
            }
            (Some(WindowLockValue::Censored), WindowControl::Interval { phase, .. }) => {
                *phase = IntervalPhase::Censored;
            }
            (_, WindowControl::Fraction { phase, .. }) => *phase = FractionPhase::Complete,
            (None, WindowControl::Interval { .. }) => {}
        }
        self.settled(&locked)
    }

    fn settled(&self, state: &WindowState) -> WindowPayoff {
        match &state.control {
            WindowControl::Interval { phase, amount } => {
                let bound = match self {
                    Self::Steps { bound } | Self::Accumulate { bound } => bound,
                    Self::Fraction { .. } => return WindowPayoff::Value(zero()),
                };
                let satisfied = match (phase, amount) {
                    (IntervalPhase::Complete, Amount::Exact(value)) => meets(value, bound),
                    (IntervalPhase::Complete | IntervalPhase::Censored, _) => {
                        matches!(bound, Bound::AtLeast(_))
                    }
                    (
                        IntervalPhase::Unactivated
                        | IntervalPhase::Inactive
                        | IntervalPhase::Active,
                        _,
                    ) => false,
                };
                WindowPayoff::Value(indicator(satisfied))
            }
            WindowControl::Fraction {
                weighted, total, ..
            } => match weighted.div(total) {
                Some(value) => self.fraction_payoff(&value),
                None => WindowPayoff::Undefined,
            },
        }
    }

    fn fraction_payoff(&self, value: &Rational) -> WindowPayoff {
        match self {
            Self::Fraction {
                read: FractionRead::Compare(bound),
                ..
            } => WindowPayoff::Value(indicator(meets(value, bound))),
            _ => WindowPayoff::Value(value.clone()),
        }
    }
}

/// The phase a `steps` or `accumulate` measure takes when its window ends
/// with it open.
fn ended(phase: IntervalPhase) -> IntervalPhase {
    match phase {
        IntervalPhase::Inactive => IntervalPhase::Unactivated,
        IntervalPhase::Active => IntervalPhase::Censored,
        decided => decided,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn meter() -> Meter {
        Meter::new(fsl_replay_base::limits::AccountingLimits::default().0)
    }

    #[trace("FR-196-AC-32", "FR-204-AC-59")]
    #[test]
    fn duration_weighting_clips_and_preserves_real_observations() {
        let measure = mean(FractionWeight::Delay);
        let direct = walk(
            &measure,
            5,
            p(false),
            &[
                Move::Delay(2),
                Move::Step(17, p(true)),
                Move::Delay(10),
                Move::Step(23, p(false)),
            ],
        );
        let split = walk(
            &measure,
            5,
            p(false),
            &[
                Move::Delay(1),
                Move::Delay(1),
                Move::Step(17, p(true)),
                Move::Delay(1),
                Move::Delay(2),
                Move::Delay(7),
                Move::Step(23, p(false)),
            ],
        );
        assert_eq!(direct, split);
        assert_eq!(direct.clock, 5);
        assert_eq!(measure.payoff(&direct), Some(WindowPayoff::Value(q(3, 5))));
        assert!(
            matches!(direct.control, WindowControl::Fraction { weighted, total, phase: FractionPhase::Complete, .. }
            if weighted == n(3) && total == n(5))
        );
        let endpoint = walk(
            &measure,
            5,
            p(false),
            &[Move::Delay(5), Move::Step(1, p(true)), Move::Tail],
        );
        assert_eq!(measure.payoff(&endpoint), Some(WindowPayoff::Value(n(0))));
    }

    #[trace("FR-196-AC-32", "FR-204-AC-59", "FSpec-FR-407-AC-27")]
    #[test]
    fn duration_weighting_distinguishes_idle_lock_and_zero_weight() {
        let measure = mean(FractionWeight::Delay);
        let idle = walk(
            &measure,
            5,
            p(false),
            &[
                Move::Delay(1),
                Move::Step(0, p(true)),
                Move::Delay(3),
                Move::Step(0, p(false)),
                Move::Tail,
            ],
        );
        assert_eq!(measure.payoff(&idle), Some(WindowPayoff::Value(q(3, 5))));
        let locked = walk(&measure, 5, p(true), &[Move::Delay(2)]);
        assert_eq!(measure.payoff(&locked), None);
        assert_eq!(measure.locked_payoff(&locked), WindowPayoff::Value(n(0)));
        assert_eq!(
            measure.payoff(&measure.start(0, false, p(true))),
            Some(WindowPayoff::Undefined)
        );
    }

    #[trace("FR-204-AC-59")]
    #[test]
    fn duration_arithmetic_preserves_the_actual_allowance_and_cancel_cause() {
        let measure = mean(FractionWeight::Delay);
        let original = measure.start(5, false, p(true));
        let mut state = original.clone();
        let mut limits = fsl_replay_base::limits::AccountingLimits::default().0;
        limits.work_units = 0;
        let stopped = measure.delay(&mut state, 2, &mut Meter::new(limits));
        assert!(matches!(
            stopped,
            Err(ProductRefusal::PredicateRefused(outcome))
                if matches!(outcome.as_ref(), fsl_eval::simulation::model::ClauseOutcome::Incomplete(_))
        ));
        assert_eq!(state, original);
        let cancel = filament_exact::Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let stopped = measure.delay(&mut state, 2, &mut meter().with_cancel(cancel));
        assert!(matches!(
            stopped,
            Err(ProductRefusal::Stopped(
                super::super::ProductStop::Cancelled(filament_exact::CancelCause::Deadline)
            ))
        ));
        assert_eq!(state, original);
    }

    fn q(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator))
            .expect("nonzero denominator")
    }

    fn n(value: i64) -> Rational {
        q(value, 1)
    }

    fn p(holds: bool) -> Reading {
        Reading {
            holds,
            ..Reading::default()
        }
    }

    fn ab(from: bool, until: bool) -> Reading {
        Reading {
            from,
            until,
            holds: false,
        }
    }

    enum Move {
        Delay(u64),
        Step(i64, Reading),
        Tail,
    }

    fn walk(measure: &WindowMeasure, horizon: u64, start: Reading, moves: &[Move]) -> WindowState {
        let mut state = measure.start(horizon, false, start);
        for next in moves {
            match next {
                Move::Delay(units) => measure
                    .delay(&mut state, *units, &mut meter())
                    .expect("admitted duration"),
                Move::Step(reward, post) => measure.step(&mut state, &n(*reward), *post),
                Move::Tail => measure
                    .enter_tail(&mut state, &mut meter())
                    .expect("admitted tail"),
            }
        }
        state
    }

    fn mean(weight: FractionWeight) -> WindowMeasure {
        WindowMeasure::Fraction {
            weight,
            read: FractionRead::Mean,
        }
    }

    fn steps_at_most(c: i64) -> WindowMeasure {
        WindowMeasure::Steps {
            bound: Bound::AtMost(n(c)),
        }
    }

    fn accumulate_at_most(c: i64) -> WindowMeasure {
        WindowMeasure::Accumulate {
            bound: Bound::AtMost(n(c)),
        }
    }

    fn value(payoff: Option<WindowPayoff>) -> Rational {
        match payoff {
            Some(WindowPayoff::Value(value)) => value,
            other => panic!("expected a decided value, got {other:?}"),
        }
    }

    /// The `Send` world of TC-709 step 6: `send` at 2 ms with cost 1 takes
    /// `phase` 0 to 1, `reply` with cost 3 takes it 1 to 2 after `reply_ms`,
    /// then the idle tail. `read` gives the reading at each `phase`.
    fn send_world(reply_ms: u64, read: impl Fn(u8) -> Reading) -> (Reading, Vec<Move>) {
        (
            read(0),
            vec![
                Move::Delay(2),
                Move::Step(1, read(1)),
                Move::Delay(reply_ms),
                Move::Step(3, read(2)),
                Move::Tail,
            ],
        )
    }

    /// FSpec FR-407-AC-27, by hand: positions stamped 0 and 2, the second
    /// time-locked, `P` true only at the first, whose leaving step has a
    /// reward of 1. Over `[0, 5]` the lock at 2 comes before the window
    /// completes: 0 both ways. Over `[0, 1]` the step lands past 1 and completes the window
    /// first: 1 both ways. Over `[0, 2]` the lock at `w = H` completes the
    /// window: `1/2` unweighted and `1/(1 + 0) = 1` weighted.
    #[test]
    #[trace("FSpec-FR-407-AC-27")]
    fn a_time_lock_counts_zero_only_before_the_window_completes() {
        let moves = [Move::Delay(2), Move::Step(1, p(false))];
        for (horizon, unweighted, weighted) in
            [(5, n(0), n(0)), (1, n(1), n(1)), (2, q(1, 2), n(1))]
        {
            for (weight, expected) in [
                (FractionWeight::Positions, &unweighted),
                (FractionWeight::Reward, &weighted),
            ] {
                let measure = mean(weight);
                let state = walk(&measure, horizon, p(true), &moves);
                assert_eq!(
                    measure.locked_payoff(&state),
                    WindowPayoff::Value(expected.clone()),
                    "over [0, {horizon}] with {weight:?}"
                );
            }
        }
    }

    /// FSpec FR-407-AC-22: positions stamped 0, 2 and 7, leaving rewards 1 and
    /// 3, `P` only at the second: `3/(1 + 3)` over `[0, 5]`; with the second
    /// position beginning the idle tail, `0/(1 + 0) = 0`.
    #[test]
    #[trace("FSpec-FR-407-AC-22")]
    fn a_reward_weighted_window_weighs_each_position_by_its_leaving_step() {
        let measure = mean(FractionWeight::Reward);
        let state = walk(
            &measure,
            5,
            p(false),
            &[
                Move::Delay(2),
                Move::Step(1, p(true)),
                Move::Delay(5),
                Move::Step(3, p(false)),
            ],
        );
        assert_eq!(value(measure.payoff(&state)), q(3, 4));
        let tail = walk(
            &measure,
            5,
            p(false),
            &[Move::Delay(2), Move::Step(1, p(true)), Move::Tail],
        );
        assert_eq!(value(measure.payoff(&tail)), n(0));
    }

    /// FSpec FR-407-AC-21, the vectors read from position 0: stamps 0, 1, 5,
    /// 6 with `P` at 1 and 5 give `2/3` over `[0, 5]`; stamps 0, 5, 5, 6 with
    /// `P` at the first 5 give `1/3`; stamps 0, 0, 1 with `P` at the first
    /// give `1/2` over `[0, 0]`.
    #[test]
    // No route reaches the unweighted fraction yet (QSL-3495): this pins the
    // monitor's branch and verifies no criterion.
    fn an_unweighted_window_divides_by_its_positions() {
        let measure = mean(FractionWeight::Positions);
        let state = walk(
            &measure,
            5,
            p(false),
            &[
                Move::Delay(1),
                Move::Step(0, p(true)),
                Move::Delay(4),
                Move::Step(0, p(true)),
                Move::Delay(1),
                Move::Step(0, p(false)),
            ],
        );
        assert_eq!(value(measure.payoff(&state)), q(2, 3));
        let state = walk(
            &measure,
            5,
            p(false),
            &[
                Move::Delay(5),
                Move::Step(0, p(true)),
                Move::Step(0, p(false)),
                Move::Delay(1),
                Move::Step(0, p(false)),
            ],
        );
        assert_eq!(value(measure.payoff(&state)), q(1, 3));
        let state = walk(
            &measure,
            0,
            p(true),
            &[
                Move::Step(0, p(false)),
                Move::Delay(1),
                Move::Step(0, p(false)),
            ],
        );
        assert_eq!(value(measure.payoff(&state)), q(1, 2));
    }

    /// FSpec FR-407-AC-23: stamps 0, 2, 2, 7, step rewards 1, 3, 2, within 5.
    /// `A` at the first and `B` at the third: 2 steps, `1 + 3 = 4`. `B` first
    /// at the fourth (7): both censored. `A` first at the fourth: both not
    /// activated.
    #[test]
    #[trace("FSpec-FR-407-AC-23")]
    fn steps_and_accumulate_count_from_a_to_b_inside_the_window() {
        let run = |measure: &WindowMeasure, at: [Reading; 4]| {
            walk(
                measure,
                5,
                at[0],
                &[
                    Move::Delay(2),
                    Move::Step(1, at[1]),
                    Move::Step(3, at[2]),
                    Move::Delay(5),
                    Move::Step(2, at[3]),
                ],
            )
        };
        let b_third = [
            ab(true, false),
            ab(false, false),
            ab(false, true),
            ab(false, false),
        ];
        let steps = run(&steps_at_most(2), b_third);
        assert_eq!(
            steps.control,
            WindowControl::Interval {
                phase: IntervalPhase::Complete,
                amount: Amount::Exact(n(2)),
            }
        );
        let cost = run(&accumulate_at_most(4), b_third);
        assert_eq!(
            cost.control,
            WindowControl::Interval {
                phase: IntervalPhase::Complete,
                amount: Amount::Exact(n(4)),
            }
        );
        let b_fourth = [
            ab(true, false),
            ab(false, false),
            ab(false, false),
            ab(false, true),
        ];
        for measure in [steps_at_most(9), accumulate_at_most(9)] {
            let state = run(&measure, b_fourth);
            assert!(matches!(
                state.control,
                WindowControl::Interval {
                    phase: IntervalPhase::Censored,
                    ..
                }
            ));
        }
        let a_fourth = [
            ab(false, false),
            ab(false, false),
            ab(false, false),
            ab(true, true),
        ];
        for measure in [steps_at_most(9), accumulate_at_most(9)] {
            let state = run(&measure, a_fourth);
            assert!(matches!(
                state.control,
                WindowControl::Interval {
                    phase: IntervalPhase::Unactivated,
                    ..
                }
            ));
        }
    }

    /// FSpec FR-407-AC-26's `steps` readings within 4: stamps 0, 3, 6 with `A`
    /// at the second and `B` at the third are censored; stamps 0, 9, 12 with
    /// `A` at the second are not activated.
    #[test]
    #[trace("FSpec-FR-407-AC-26")]
    fn a_steps_window_starts_at_the_activating_position() {
        let measure = steps_at_most(9);
        let censored = walk(
            &measure,
            4,
            ab(false, false),
            &[
                Move::Delay(3),
                Move::Step(0, ab(true, false)),
                Move::Delay(3),
                Move::Step(0, ab(false, true)),
            ],
        );
        assert!(matches!(
            censored.control,
            WindowControl::Interval {
                phase: IntervalPhase::Censored,
                ..
            }
        ));
        let late = walk(
            &measure,
            4,
            ab(false, false),
            &[
                Move::Delay(9),
                Move::Step(0, ab(true, false)),
                Move::Delay(3),
                Move::Step(0, ab(false, true)),
            ],
        );
        assert!(matches!(
            late.control,
            WindowControl::Interval {
                phase: IntervalPhase::Unactivated,
                ..
            }
        ));
    }

    /// FSpec FR-421-AC-15's runs: `fraction holds(c.phase = 1) weighted by
    /// cost` over `[0, 5]` is `3/(1 + 3) = 3/4` (`reply` lands at 12, past
    /// the window, and still weighs `phase = 1`); over `[0, 1]` it is `0/1`;
    /// with `reply` at 3 ms the position stamped 5 is in the window and
    /// weighs 0: `3/4`.
    #[test]
    #[trace("FSpec-FR-421-AC-15")]
    fn send_world_weighted_fraction_rows() {
        let measure = mean(FractionWeight::Reward);
        for (reply, horizon, expected) in [(10, 5, q(3, 4)), (10, 1, n(0)), (3, 5, q(3, 4))] {
            let (start, moves) = send_world(reply, |phase| p(phase == 1));
            let state = walk(&measure, horizon, start, &moves);
            assert_eq!(
                value(measure.payoff(&state)),
                expected,
                "reply {reply} ms over [0, {horizon}]"
            );
        }
    }

    /// FSpec FR-421-AC-16's runs: from `phase = 0` until `phase = 2` within
    /// 12 the window holds the positions stamped 0, 2 and 12; 2 steps and
    /// cost `1 + 3 = 4`, so `<= 2` and `<= 4` each pay 1.
    #[test]
    #[trace("FSpec-FR-421-AC-16")]
    fn send_world_steps_and_accumulate_within_twelve() {
        let read = |phase: u8| ab(phase == 0, phase == 2);
        for measure in [steps_at_most(2), accumulate_at_most(4)] {
            let (start, moves) = send_world(10, read);
            let state = walk(&measure, 12, start, &moves);
            assert_eq!(value(measure.payoff(&state)), n(1), "{measure:?}");
        }
    }

    /// FSpec FR-421-AC-17's runs: from `phase = 1` within 11 the window starts
    /// at position 0 and holds the positions stamped 0 and 2; `B` holds at
    /// neither, so both measures are censored and `<= 5` pays 0.
    #[test]
    #[trace("FSpec-FR-421-AC-17")]
    fn send_world_window_from_the_activating_position_censors() {
        let read = |phase: u8| ab(phase == 1, phase == 2);
        for measure in [steps_at_most(5), accumulate_at_most(5)] {
            let (start, moves) = send_world(10, read);
            let state = walk(&measure, 11, start, &moves);
            assert!(matches!(
                state.control,
                WindowControl::Interval {
                    phase: IntervalPhase::Censored,
                    ..
                }
            ));
            assert_eq!(state.clock, 12);
            assert_eq!(value(measure.payoff(&state)), n(0), "{measure:?}");
        }
    }

    /// FR-204-AC-27's censored `steps` row: from `phase = 0` within 11 the
    /// third position (12) is past the window; censored, `<= 5` pays 0.
    #[test]
    #[trace("FR-204-AC-27")]
    fn send_world_steps_from_origin_within_eleven_is_censored() {
        let measure = steps_at_most(5);
        let (start, moves) = send_world(10, |phase| ab(phase == 0, phase == 2));
        let state = walk(&measure, 11, start, &moves);
        assert_eq!(value(measure.payoff(&state)), n(0));
    }

    /// FR-204-AC-28's time-locked rows: after `send` at 2 the zero-delay
    /// `retry` loop is a time-lock at `w = 2`. `fraction holds(c.phase = 0)
    /// weighted by cost` over `[0, 5]` locks before the window completes: 0.
    /// Over `[0, 1]` `send` lands past 1 and completes the window at `1/1`
    /// first, which the time-lock keeps. `steps from phase = 0 until phase =
    /// 2 within 5 <= 2` is active at the time-lock: censored, 0. The retry
    /// steps clip the amount above `c`, so the loop closes on one state.
    #[test]
    #[trace("FR-204-AC-28")]
    fn send_world_zeno_retry_is_read_as_a_time_lock() {
        let fraction = mean(FractionWeight::Reward);
        let read = |phase: u8| p(phase == 0);
        let retry = |measure: &WindowMeasure, horizon: u64, start: Reading, retries: u32| {
            let mut moves = vec![Move::Delay(2), Move::Step(1, read(1))];
            moves.extend((0..retries).map(|_| Move::Step(0, read(1))));
            walk(measure, horizon, start, &moves)
        };
        let early = retry(&fraction, 5, read(0), 3);
        assert_eq!(fraction.payoff(&early), None);
        assert_eq!(fraction.locked_payoff(&early), WindowPayoff::Value(n(0)));
        let completed = retry(&fraction, 1, read(0), 3);
        assert_eq!(value(fraction.payoff(&completed)), n(1));
        assert_eq!(
            fraction.locked_payoff(&completed),
            WindowPayoff::Value(n(1))
        );

        let steps = steps_at_most(2);
        let read = |phase: u8| ab(phase == 0, phase == 2);
        let mut state = steps.start(5, false, read(0));
        steps
            .delay(&mut state, 2, &mut meter())
            .expect("admitted duration");
        steps.step(&mut state, &n(1), read(1));
        let mut seen = Vec::new();
        for _ in 0..4 {
            steps.step(&mut state, &n(0), read(1));
            seen.push(state.clone());
        }
        assert_eq!(seen[2], seen[3], "the clipped amount closes the loop");
        assert_eq!(steps.locked_payoff(&state), WindowPayoff::Value(n(0)));
    }

    /// FR-204-AC-28's tie: `retry` and `reply` both draw 0 ms at 2 ms and fire
    /// once each still enabled, in one order: `reply` first (`k = 0` retries)
    /// or `retry` then `reply` (`k = 1`). There is no cycle. The fraction is
    /// `3/4` in both orders at `retry` cost 0; `steps ... <= 2` counts
    /// `k + 2` and pays 1 only at `k = 0`. With `retry` at cost 1 the orders
    /// give `3/4` and `4/5`, whose even mean is the item's `31/40`.
    #[test]
    #[trace("FR-204-AC-28")]
    fn send_world_tied_zero_delay_rows() {
        let run =
            |measure: &WindowMeasure, read: &dyn Fn(u8) -> Reading, retry_cost: i64, k: i64| {
                let mut moves = vec![Move::Delay(2), Move::Step(1, read(1))];
                moves.extend((0..k).map(|_| Move::Step(retry_cost, read(1))));
                moves.extend([Move::Step(3, read(2)), Move::Tail]);
                walk(measure, 5, read(0), &moves)
            };
        let fraction = mean(FractionWeight::Reward);
        let holds = |phase: u8| p(phase == 1);
        for k in 0..2 {
            assert_eq!(
                value(fraction.payoff(&run(&fraction, &holds, 0, k))),
                q(3, 4)
            );
            assert_eq!(
                value(fraction.payoff(&run(&fraction, &holds, 1, k))),
                q(k + 3, k + 4)
            );
        }
        let steps = steps_at_most(2);
        let interval = |phase: u8| ab(phase == 0, phase == 2);
        assert_eq!(value(steps.payoff(&run(&steps, &interval, 0, 0))), n(1));
        for k in 1..2 {
            assert_eq!(value(steps.payoff(&run(&steps, &interval, 0, k))), n(0));
        }
    }

    /// FSpec FR-407-AC-28: positions stamped 0 and 2, `P` only at the
    /// first, whose leaving step has reward 0. Weighted over `[0, 1]` the
    /// window of the first position weighs 0 in total: no value. Unweighted
    /// it is `1/1 = 1`. FR-204-AC-28's zero-weight `Send` row is this run.
    #[test]
    #[trace("FSpec-FR-407-AC-28", "FR-204-AC-28")]
    fn a_window_of_total_weight_zero_is_undefined() {
        let moves = [Move::Delay(2), Move::Step(0, p(false))];
        let weighted = mean(FractionWeight::Reward);
        let state = walk(&weighted, 1, p(true), &moves);
        assert_eq!(weighted.payoff(&state), Some(WindowPayoff::Undefined));
        let unweighted = mean(FractionWeight::Positions);
        let state = walk(&unweighted, 1, p(true), &moves);
        assert_eq!(value(unweighted.payoff(&state)), n(1));
    }

    /// FSpec FR-421 "Time-window measures": over `Send` the window `[0, 5]`
    /// completes at 5 ms, but the fraction stays collecting until `reply`
    /// leaves the position stamped 2 ms at 12 ms, and only then is complete
    /// with `3/(1 + 3)`.
    #[test]
    #[trace("FSpec-FR-421-AC-15")]
    fn a_fraction_collects_until_its_last_position_is_left() {
        let measure = mean(FractionWeight::Reward);
        let mut state = measure.start(5, false, p(false));
        measure
            .delay(&mut state, 2, &mut meter())
            .expect("admitted duration");
        measure.step(&mut state, &n(1), p(true));
        measure
            .delay(&mut state, 10, &mut meter())
            .expect("admitted duration");
        assert_eq!(state.clock, 6);
        assert_eq!(
            measure.payoff(&state),
            None,
            "collecting past the window end"
        );
        measure.step(&mut state, &n(3), p(false));
        assert!(matches!(
            state.control,
            WindowControl::Fraction {
                phase: FractionPhase::Complete,
                ..
            }
        ));
        assert_eq!(value(measure.payoff(&state)), q(3, 4));
    }

    /// A delay from `w = 0` past `H` with no step fixes an unweighted
    /// window's positions, so the fraction is complete there: `P` at
    /// position 0 only gives `1/1`. A reward-weighted fraction stays
    /// collecting until the step leaving position 0 weighs it.
    #[test]
    #[trace("FSpec-FR-421-AC-15")]
    fn a_delay_past_the_window_completes_only_an_unweighted_fraction() {
        let unweighted = mean(FractionWeight::Positions);
        let state = walk(&unweighted, 5, p(true), &[Move::Delay(6)]);
        assert_eq!(state.clock, 6);
        assert!(state.is_decided(), "no position is left to read");
        assert_eq!(value(unweighted.payoff(&state)), n(1));

        let weighted = mean(FractionWeight::Reward);
        let mut state = walk(&weighted, 5, p(true), &[Move::Delay(6)]);
        assert_eq!(state.clock, 6);
        assert_eq!(weighted.payoff(&state), None, "awaits its leaving step");
        weighted.step(&mut state, &n(2), p(false));
        assert_eq!(value(weighted.payoff(&state)), n(1));
    }

    /// A `probability [fraction ... op θ']` payoff compares the value, and a
    /// time-lock before the window completes reads as the value 0.
    #[test]
    #[trace("FSpec-FR-407-AC-27")]
    fn a_compared_fraction_pays_its_comparison() {
        let measure = WindowMeasure::Fraction {
            weight: FractionWeight::Reward,
            read: FractionRead::Compare(Bound::AtMost(q(1, 4))),
        };
        let (start, moves) = send_world(10, |phase| p(phase == 1));
        let state = walk(&measure, 5, start, &moves);
        assert_eq!(value(measure.payoff(&state)), n(0));
        let early = walk(
            &measure,
            5,
            p(true),
            &[Move::Delay(2), Move::Step(1, p(false))],
        );
        assert_eq!(measure.locked_payoff(&early), WindowPayoff::Value(n(1)));
    }

    /// FR-921-AC-5's hand check of B-10's locked-window entries: an inactive
    /// steps measure locked pays 0 (not activated), an active one pays
    /// `[+infinity <= 5] = 0` and `[+infinity >= 5] = 1` (censored), and a
    /// fraction collecting below its horizon pays 0; each is the value the
    /// table names, written here by hand.
    #[test]
    #[trace("FR-921-AC-5")]
    fn each_locked_window_entry_reads_as_stated_by_hand() {
        assert_eq!(LOCKED_WINDOW_MEASURE.len(), 3);
        let at_most = steps_at_most(5);
        let at_least = WindowMeasure::Steps {
            bound: Bound::AtLeast(n(5)),
        };
        let inactive = at_most.start(5, false, ab(false, false));
        assert_eq!(at_most.locked_payoff(&inactive), WindowPayoff::Value(n(0)));
        assert_eq!(at_least.locked_payoff(&inactive), WindowPayoff::Value(n(0)));
        let active = at_most.start(5, false, ab(true, false));
        assert_eq!(at_most.locked_payoff(&active), WindowPayoff::Value(n(0)));
        assert_eq!(at_least.locked_payoff(&active), WindowPayoff::Value(n(1)));
        let fraction = mean(FractionWeight::Reward);
        let collecting = walk(
            &fraction,
            5,
            p(true),
            &[Move::Delay(2), Move::Step(1, p(true))],
        );
        assert_eq!(
            fraction.locked_payoff(&collecting),
            WindowPayoff::Value(n(0))
        );
    }

    /// The window clock is capped at `H + 1` and frozen once decided.
    #[test]
    #[trace("FR-204-AC-27")]
    fn the_window_clock_caps_and_freezes() {
        let measure = steps_at_most(5);
        let mut state = measure.start(3, false, ab(false, false));
        measure
            .delay(&mut state, 10, &mut meter())
            .expect("admitted duration");
        assert_eq!(state.clock, 4);
        assert!(state.is_decided());
        measure
            .delay(&mut state, 1, &mut meter())
            .expect("admitted duration");
        assert_eq!(state.clock, 4);
    }
}
