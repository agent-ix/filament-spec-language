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
//! Delay weighting instead clips each contribution at H and holds the last
//! actual predicate reading through private delay subdivisions. Its tick sums
//! become physical durations only at the funded native key boundary.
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
//! then pass the absorption search. The `timed_axes` window-slot tests guard this reading.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::probabilistic::Bound;
use filament_exact::{Integer, Rational};
use fsl_eval::probabilistic::MeasureComparison;
use fsl_eval::simulation::model::{WindowLock, WindowLockValue, LOCKED_WINDOW_MEASURE};
use ix_trace_rs::implements;

/// The window query of a checked claim.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct WindowQuery {
    /// The scaled horizon `H`.
    pub(super) horizon: u64,
    /// The measure.
    pub(super) kind: WindowKind,
}

/// The measure a window query reads.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum WindowKind {
    /// `steps from holds(A) until holds(B) within h`, compared `op c`.
    Steps(MeasureComparison, Rational),
    /// `accumulate R from holds(A) until holds(B) within h`, compared `op c`.
    Accumulate(MeasureComparison, Rational),
    /// `fraction holds(P) over [0, h]`.
    Fraction {
        /// The authored weighting, independently derived from the claim.
        weight: FractionWeight,
        /// `Some(op θ')` for `probability [fraction ... op θ']`, `None` for
        /// `mean of (fraction ...)`.
        compare: Option<Bound>,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FractionWeight {
    #[cfg(test)]
    Positions,
    Reward,
    /// Original ticks per model time unit; no region refinement is applied.
    Delay {
        scale: u64,
    },
}

/// The checker's readings at one position: `A`, `B` and `P`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Observed {
    pub(super) a: bool,
    pub(super) b: bool,
    pub(super) p: bool,
}

/// A window amount or sum: admitted once under the check and shared by the
/// window states that carry it.
pub(super) type Amount = filament_exact::StorageBox<Rational>;

/// An amount since activation: `None` for every amount above `c`.
type Count = Option<Amount>;

/// `value` admitted as a window amount.
///
/// # Errors
///
/// The check's stop record when the admission reaches a bound.
fn held(meter: &ProbabilityCheck<'_>, value: Rational) -> Result<Amount, ProbabilityDocumentError> {
    super::residual::held(meter, value)
}

/// The measure part of the checker's window state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Monitor {
    /// `A` has held at no window position.
    Waiting,
    /// Activated and still open.
    Counting(Count),
    /// `B` held at a window position after activation.
    Reached(Count),
    /// The window ended while counting, with the amount it had reached.
    Censored(Count),
    /// The window ended before activation.
    Unactivated,
    /// A fraction still reading or weighing positions; `here` is `P` at the
    /// current position, `t` and `total` the sums so far.
    Collecting {
        here: bool,
        t: Amount,
        total: Amount,
    },
    /// A fraction whose window is complete.
    Closed {
        t: Amount,
        total: Amount,
    },
    /// Duration ticks priced by the last actual predicate reading. The
    /// denominator is the existing window clock, not another running sum.
    DelayCollecting {
        here: bool,
        ticks: u64,
    },
    DelayClosed {
        ticks: u64,
    },
}

/// The checker's window state: the window clock and the monitor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Window {
    pub(super) w: u64,
    pub(super) monitor: Monitor,
}

/// The terminal payoff the checker derives for a decided window state.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum Payoff {
    Value(Rational),
    /// A complete fraction of total weight 0.
    Undefined,
}

/// A borrowed view of the existing item allowance, never a new quota.
pub(super) struct Arithmetic<'a, 'c> {
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) meter: &'a ProbabilityCheck<'c>,
    pub(super) storage: &'a mut u64,
    pub(super) cancel: &'a filament_exact::Cancel,
}

impl Arithmetic<'_, '_> {
    #[implements("FR-921-AC-38")]
    fn integer(&mut self, value: u64) -> Result<Rational, ProbabilityDocumentError> {
        super::charge_work(self.meter, self.cancel, 1)?;
        // Two at-most-one-word integer magnitudes plus their scalar header.
        super::reserve_storage(
            self.storage,
            std::mem::size_of::<Rational>().saturating_add(4 * std::mem::size_of::<u64>()),
            self.limits,
        )?;
        let value = self.meter.from_integer(&Integer::from(value))?;
        super::super::check_scalar(&value, self.limits)?;
        Ok(value)
    }

    #[implements("FR-921-AC-38")]
    fn ratio(
        &mut self,
        numerator: u64,
        denominator: u64,
    ) -> Result<Rational, ProbabilityDocumentError> {
        if denominator == 0 {
            return Err(ProbabilityDocumentError::Malformed);
        }
        let numerator = self.integer(numerator)?;
        let denominator = self.integer(denominator)?;
        super::reserve_storage(
            self.storage,
            std::mem::size_of::<Rational>().saturating_add(4 * std::mem::size_of::<u64>()),
            self.limits,
        )?;
        let result = super::super::arithmetic(
            filament_exact::RationalArithmetic::Divide(&numerator, &denominator),
            self.meter,
            self.cancel,
        )?;
        super::super::check_scalar(&result, self.limits)?;
        Ok(result)
    }
}

fn int(meter: &ProbabilityCheck<'_>, value: i64) -> Result<Rational, ProbabilityDocumentError> {
    meter.integer(value)
}

fn truth(meter: &ProbabilityCheck<'_>, value: bool) -> Result<Rational, ProbabilityDocumentError> {
    int(meter, i64::from(value))
}

fn satisfies(
    meter: &ProbabilityCheck<'_>,
    value: &Rational,
    bound: &Bound,
) -> Result<bool, ProbabilityDocumentError> {
    match bound {
        Bound::AtMost(c) => meter.le(value, c),
        Bound::AtLeast(c) => meter.ge(value, c),
    }
}

impl Window {
    /// Whether the measure is still undecided.
    pub(super) fn open(&self) -> bool {
        matches!(
            self.monitor,
            Monitor::Waiting
                | Monitor::Counting(_)
                | Monitor::Collecting { .. }
                | Monitor::DelayCollecting { .. }
        )
    }

    /// The window has ended with the measure open: close it as FR-920 does.
    fn end(&mut self) {
        self.monitor = match std::mem::replace(&mut self.monitor, Monitor::Unactivated) {
            Monitor::Waiting => Monitor::Unactivated,
            Monitor::Counting(count) => Monitor::Censored(count),
            Monitor::Collecting { t, total, .. } => Monitor::Closed { t, total },
            Monitor::DelayCollecting { ticks, .. } => Monitor::DelayClosed { ticks },
            decided => decided,
        };
    }
}

impl WindowQuery {
    fn delay_scale(&self) -> Option<u64> {
        match self.kind {
            WindowKind::Fraction {
                weight: FractionWeight::Delay { scale },
                ..
            } => Some(scale),
            _ => None,
        }
    }
    fn cap(&self) -> u64 {
        self.horizon.saturating_add(1)
    }

    #[implements("FR-204-AC-56")]
    fn threshold(&self) -> Option<&Rational> {
        match &self.kind {
            WindowKind::Steps(_, c) | WindowKind::Accumulate(_, c) => Some(c),
            WindowKind::Fraction { .. } => None,
        }
    }

    /// The interval measure's monitor on reading `seen` at a window position.
    ///
    /// # Errors
    ///
    /// The check's stop record when the zero amount reaches a bound.
    fn read_interval(
        monitor: Monitor,
        seen: Observed,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Monitor, ProbabilityDocumentError> {
        Ok(match monitor {
            Monitor::Waiting if seen.a && seen.b => {
                Monitor::Reached(Some(held(meter, int(meter, 0)?)?))
            }
            Monitor::Waiting if seen.a => Monitor::Counting(Some(held(meter, int(meter, 0)?)?)),
            Monitor::Counting(count) if seen.b => Monitor::Reached(count),
            other => other,
        })
    }

    /// Position 0, at window clock 0.
    ///
    /// # Errors
    ///
    /// The check's stop record when an initial sum reaches a bound.
    #[implements("FR-196-AC-32", "FR-921-AC-38")]
    #[implements("FR-204-AC-56")]
    pub(super) fn initial(
        &self,
        seen: Observed,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Window, ProbabilityDocumentError> {
        let monitor = match &self.kind {
            WindowKind::Steps(..) | WindowKind::Accumulate(..) => {
                Self::read_interval(Monitor::Waiting, seen, meter)?
            }
            WindowKind::Fraction {
                weight: FractionWeight::Reward,
                ..
            } => Monitor::Collecting {
                here: seen.p,
                t: held(meter, int(meter, 0)?)?,
                total: held(meter, int(meter, 0)?)?,
            },
            #[cfg(test)]
            WindowKind::Fraction {
                weight: FractionWeight::Positions,
                ..
            } => Monitor::Collecting {
                here: seen.p,
                t: held(meter, truth(meter, seen.p)?)?,
                total: held(meter, int(meter, 1)?)?,
            },
            WindowKind::Fraction {
                weight: FractionWeight::Delay { .. },
                ..
            } => {
                if self.horizon == 0 {
                    Monitor::DelayClosed { ticks: 0 }
                } else {
                    Monitor::DelayCollecting {
                        here: seen.p,
                        ticks: 0,
                    }
                }
            }
        };
        Ok(Window { w: 0, monitor })
    }

    /// A delay of `units`: it advances the clock of an open measure and reads
    /// no position. Past `H` it ends the window of an interval measure and of
    /// an unweighted fraction, whose positions are then all read; a weighted
    /// fraction waits for the step that leaves its last window position.
    #[implements(
        "FR-196-AC-32",
        "FR-921-AC-38",
        "FSpec-FR-725-AC-23",
        "FSpec-FR-725-AC-24"
    )]
    pub(super) fn advance(
        &self,
        window: &Window,
        units: u64,
    ) -> Result<Window, ProbabilityDocumentError> {
        let mut next = window.clone();
        if !next.open() {
            return Ok(next);
        }
        if let Monitor::DelayCollecting { here, ticks } = next.monitor {
            if next.w > self.horizon || ticks > next.w {
                return Err(ProbabilityDocumentError::Malformed);
            }
            let contribution = units.min(self.horizon - next.w);
            let ticks = if here {
                ticks
                    .checked_add(contribution)
                    .ok_or(ProbabilityDocumentError::KeySizeOverflow)?
            } else {
                ticks
            };
            next.w += contribution;
            next.monitor = if next.w == self.horizon {
                Monitor::DelayClosed { ticks }
            } else {
                Monitor::DelayCollecting { here, ticks }
            };
            return Ok(next);
        }
        next.w = next.w.saturating_add(units).min(self.cap());
        let awaits_leaving_step = matches!(
            (&self.kind, &next.monitor),
            (
                WindowKind::Fraction {
                    weight: FractionWeight::Reward,
                    ..
                },
                Monitor::Collecting { .. }
            )
        );
        if next.w > self.horizon && !awaits_leaving_step {
            next.end();
        }
        Ok(next)
    }

    /// A discrete step of reward `reward` to a post-state read as `seen`.
    ///
    /// # Errors
    ///
    /// The check's stop record when a sum or an amount reaches a bound.
    #[implements("FR-196-AC-32", "FR-921-AC-38")]
    #[implements("FR-204-AC-56")]
    pub(super) fn fire(
        &self,
        window: &Window,
        reward: &Rational,
        seen: Observed,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Window, ProbabilityDocumentError> {
        let mut next = window.clone();
        if !next.open() {
            return Ok(next);
        }
        let inside = next.w <= self.horizon;
        let monitor = std::mem::replace(&mut next.monitor, Monitor::Unactivated);
        next.monitor = match (&self.kind, monitor) {
            (WindowKind::Fraction { weight, .. }, Monitor::Collecting { here, t, total }) => {
                let (t, total) = if *weight == FractionWeight::Reward {
                    let t = if here {
                        held(meter, meter.add(&t, reward)?)?
                    } else {
                        t
                    };
                    (t, held(meter, meter.add(&total, reward)?)?)
                } else if inside {
                    (
                        held(meter, meter.add(&t, &truth(meter, seen.p)?)?)?,
                        held(meter, meter.add(&total, &int(meter, 1)?)?)?,
                    )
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
            (
                WindowKind::Fraction {
                    weight: FractionWeight::Delay { .. },
                    ..
                },
                Monitor::DelayCollecting { ticks, .. },
            ) => Monitor::DelayCollecting {
                here: seen.p,
                ticks,
            },
            (kind, Monitor::Counting(count)) => {
                let grown = match count {
                    None => None,
                    Some(amount) => {
                        let amount = match kind {
                            WindowKind::Steps(..) => meter.add(&amount, &int(meter, 1)?)?,
                            _ => meter.add(&amount, reward)?,
                        };
                        let within = match self.threshold() {
                            Some(c) => meter.le(&amount, c)?,
                            None => false,
                        };
                        if within {
                            Some(held(meter, amount)?)
                        } else {
                            None
                        }
                    }
                };
                if inside {
                    Self::read_interval(Monitor::Counting(grown), seen, meter)?
                } else {
                    Monitor::Censored(grown)
                }
            }
            (_, Monitor::Waiting) if !inside => Monitor::Unactivated,
            (_, monitor) if inside => Self::read_interval(monitor, seen, meter)?,
            (_, monitor) => monitor,
        };
        Ok(next)
    }

    /// Entry into the idle tail, whose stutters repeat the quiescent state:
    /// an open interval measure's window ends with it open, and a weighted
    /// fraction is complete, every later position weighing 0. An unweighted
    /// fraction reads each stutter as a position through [`Self::fire`].
    #[implements("FR-196-AC-32", "FR-921-AC-38", "FSpec-FR-725-AC-24")]
    pub(super) fn tail(&self, window: &Window) -> Result<Window, ProbabilityDocumentError> {
        if matches!(
            self.kind,
            WindowKind::Fraction {
                weight: FractionWeight::Delay { .. },
                ..
            }
        ) {
            return self.advance(window, self.horizon.saturating_sub(window.w));
        }
        let mut next = window.clone();
        #[cfg(test)]
        let unweighted = matches!(
            self.kind,
            WindowKind::Fraction {
                weight: FractionWeight::Positions,
                ..
            }
        );
        #[cfg(not(test))]
        let unweighted = false;
        if next.open() && !unweighted {
            next.end();
        }
        Ok(next)
    }

    /// The payoff of a decided state; `None` while the measure is open.
    ///
    /// # Errors
    ///
    /// The check's stop record when the payoff's arithmetic reaches a bound.
    #[implements("FR-204-AC-56")]
    pub(super) fn payoff(
        &self,
        window: &Window,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Option<Payoff>, ProbabilityDocumentError> {
        Ok(match (&self.kind, &window.monitor) {
            (
                _,
                Monitor::Waiting
                | Monitor::Counting(_)
                | Monitor::Collecting { .. }
                | Monitor::DelayCollecting { .. }
                | Monitor::DelayClosed { .. },
            ) => None,
            (_, Monitor::Unactivated) => Some(Payoff::Value(int(meter, 0)?)),
            (WindowKind::Steps(op, _) | WindowKind::Accumulate(op, _), Monitor::Censored(_))
            | (WindowKind::Steps(op, _) | WindowKind::Accumulate(op, _), Monitor::Reached(None)) => {
                Some(Payoff::Value(truth(
                    meter,
                    matches!(op, MeasureComparison::Ge),
                )?))
            }
            (
                WindowKind::Steps(op, threshold) | WindowKind::Accumulate(op, threshold),
                Monitor::Reached(Some(amount)),
            ) => {
                let holds = match op {
                    MeasureComparison::Le => meter.le(amount, threshold)?,
                    MeasureComparison::Lt => meter.lt(amount, threshold)?,
                    MeasureComparison::Ge => meter.ge(amount, threshold)?,
                };
                Some(Payoff::Value(truth(meter, holds)?))
            }
            (WindowKind::Fraction { compare, .. }, Monitor::Closed { t, total }) => {
                Some(if total.is_zero() {
                    Payoff::Undefined
                } else {
                    let value = meter.div(t, total)?;
                    Payoff::Value(Self::fraction_value(compare.as_ref(), value, meter)?)
                })
            }
            (WindowKind::Fraction { .. }, Monitor::Censored(_) | Monitor::Reached(_))
            | (WindowKind::Steps(..) | WindowKind::Accumulate(..), Monitor::Closed { .. }) => {
                Some(Payoff::Value(int(meter, 0)?))
            }
        })
    }

    /// A fraction's value, or its comparison's truth when it is compared.
    ///
    /// # Errors
    ///
    /// The check's stop record when the comparison reaches a bound.
    fn fraction_value(
        compare: Option<&Bound>,
        value: Rational,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Rational, ProbabilityDocumentError> {
        match compare {
            Some(bound) => truth(meter, satisfies(meter, &value, bound)?),
            None => Ok(value),
        }
    }

    #[implements("FR-196-AC-32", "FR-921-AC-38", "FSpec-FR-725-AC-24")]
    fn payoff_with(
        &self,
        window: &Window,
        work: &mut Arithmetic<'_, '_>,
    ) -> Result<Option<Payoff>, ProbabilityDocumentError> {
        if self.delay_scale().is_none() {
            return self.payoff(window, work.meter);
        }
        match window.monitor {
            Monitor::Waiting => Ok(None),
            Monitor::DelayCollecting { ticks, .. }
                if ticks <= window.w && window.w < self.horizon =>
            {
                Ok(None)
            }
            Monitor::DelayClosed { ticks } if ticks <= window.w && window.w == self.horizon => {
                if window.w == 0 {
                    return Ok(Some(Payoff::Undefined));
                }
                let value = work.ratio(ticks, window.w)?;
                Ok(Some(Payoff::Value(self.delay_fraction_value(value, work)?)))
            }
            _ => Err(ProbabilityDocumentError::Malformed),
        }
    }

    #[implements("FR-921-AC-38")]
    fn delay_fraction_value(
        &self,
        value: Rational,
        work: &mut Arithmetic<'_, '_>,
    ) -> Result<Rational, ProbabilityDocumentError> {
        let WindowKind::Fraction { compare, .. } = &self.kind else {
            return Err(ProbabilityDocumentError::Malformed);
        };
        let Some(compare) = compare else {
            return Ok(value);
        };
        let (operator, threshold) = match compare {
            Bound::AtMost(threshold) => (filament_exact::OrderingOperator::LessOrEqual, threshold),
            Bound::AtLeast(threshold) => {
                (filament_exact::OrderingOperator::GreaterOrEqual, threshold)
            }
        };
        super::super::check_scalar(threshold, work.limits)?;
        let holds =
            super::super::measure::ordered(operator, &value, threshold, work.meter, work.cancel)?;
        work.integer(u64::from(holds))
    }

    #[implements("FR-921-AC-38")]
    fn locked_with(
        &self,
        window: &Window,
        work: &mut Arithmetic<'_, '_>,
    ) -> Result<Payoff, ProbabilityDocumentError> {
        if self.delay_scale().is_none() {
            return self.locked(window, work.meter);
        }
        if matches!(window.monitor, Monitor::Waiting) {
            return Ok(Payoff::Value(work.integer(0)?));
        }
        if window.w < self.horizon {
            let zero = work.integer(0)?;
            return Ok(Payoff::Value(self.delay_fraction_value(zero, work)?));
        }
        self.payoff_with(window, work)?
            .ok_or(ProbabilityDocumentError::Malformed)
    }

    /// The value of a time-locked state, from its own clock and monitor
    /// (FSpec FR-416 "How claims read a time-lock", FSpec FR-407 "Fraction"):
    /// waiting is not activated, counting is censored; a collecting fraction
    /// counts 0 when its clock is below `H`, and at `w >= H` its window
    /// completes at the time-lock with the sums it has.
    ///
    /// An open measure's value is B-10's [`LOCKED_WINDOW_MEASURE`] entry for
    /// the checker's own reading of the state.
    ///
    /// # Errors
    ///
    /// The check's stop record when the value's arithmetic reaches a bound.
    #[implements("FSpec-FR-407-AC-27")]
    pub(super) fn locked(
        &self,
        window: &Window,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Payoff, ProbabilityDocumentError> {
        let reading = match &window.monitor {
            Monitor::Waiting => Some(WindowLock::Inactive),
            Monitor::Counting(_) => Some(WindowLock::Active),
            Monitor::Collecting { .. } if window.w < self.horizon => {
                Some(WindowLock::CollectingBeforeEnd)
            }
            _ => None,
        };
        let entry = reading.and_then(|reading| {
            LOCKED_WINDOW_MEASURE
                .iter()
                .find(|(lock, _)| *lock == reading)
                .map(|(_, value)| *value)
        });
        let mut ended = window.clone();
        match (entry, &self.kind) {
            (Some(WindowLockValue::Zero), WindowKind::Fraction { compare, .. }) => {
                return Ok(Payoff::Value(Self::fraction_value(
                    compare.as_ref(),
                    int(meter, 0)?,
                    meter,
                )?));
            }
            (Some(WindowLockValue::Unactivated), _) => ended.monitor = Monitor::Unactivated,
            (Some(WindowLockValue::Censored), _) => {
                if let Monitor::Counting(count) = &window.monitor {
                    ended.monitor = Monitor::Censored(count.clone());
                }
            }
            _ => ended.end(),
        }
        match self.payoff(&ended, meter)? {
            Some(payoff) => Ok(payoff),
            None => Ok(Payoff::Value(int(meter, 0)?)),
        }
    }
}

// -- the checker's wiring of the window monitor -------------------------------

use std::cell::RefCell;
use std::rc::Rc;

use super::{
    claim_binding, enumerate_digital_deadline, expansion_stop, read_truths, time_units, Phase,
    Watch,
};
use crate::probability_certificate::document::{
    ProbabilityCertificateDocument, ProbabilityDocumentError, ProbabilityDocumentLimits,
    TimedProbabilityRoute,
};
use crate::probability_certificate::{
    end_components, nonprogressive_end_components, stops_for_every_scheduler, CertificateRole,
    CheckerGraph, CheckerState, ComponentKind, ExactProbabilityCertificate,
    ExactProbabilityCertificateCheck, ExactProbabilityGraphError, GraphWork, ProbabilityBoundSide,
    ProbabilityBounds, ProbabilityCertificateLocus, ProbabilityCertificateRejection,
    ProbabilityCertificateRule, ProbabilityCheck, ProbabilityObjective, ProbabilityProductKey,
    RewardValues, SubsystemBoundKind, ValueRelation,
};
use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::FractionMeasure;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::Weighting;
use filament_exact::{Cancel, Identifier, Value};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, TimedSystem};
use serde_json::{json, Value as JsonValue};

/// FR-196's reward descriptor of an `accumulate` or a weighted fraction, as
/// the checker derives it: `[model, name]` and the reward's unit.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct RewardMember {
    reward: JsonValue,
    unit: JsonValue,
}

/// The checker's window state with what its key members need.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Keyed {
    pub(super) window: Window,
    /// An `on each` instance whose guard has not yet held: no window product
    /// has started, so the key carries no claim clock, monitor or accumulator.
    pub(super) pending: bool,
    pub(super) query: Rc<WindowQuery>,
    pub(super) reward: Option<Rc<RewardMember>>,
}

/// What the digital enumerator reads for a time-window measure.
pub(super) struct WindowWatch<'a> {
    pub(super) query: Rc<WindowQuery>,
    from: Option<&'a CheckedPredicate>,
    until: Option<&'a CheckedPredicate>,
    holds: Option<&'a CheckedPredicate>,
    reward_name: Option<&'a Identifier>,
    /// The `on each` guard, when written; the window starts at its first true
    /// position (FR-875-AC-11).
    guard: Option<&'a filament_checked::model::probabilistic::CheckedPredicate>,
    /// The activation instance the guard is read for, set by `rebuild`.
    pub(super) instance: RefCell<Option<filament_exact::ObjectReference>>,
    /// The decided states whose window has total weight 0: no value, so the
    /// claim reads an undefined fraction there (FSpec FR-407-AC-28).
    pub(super) undefined: RefCell<BTreeSet<ProbabilityProductKey>>,
    reward: Option<Rc<RewardMember>>,
    /// The time-lock value of every open state the enumerator reached, for
    /// the lock pre-pass.
    pub(super) open: RefCell<BTreeMap<ProbabilityProductKey, Payoff>>,
}

/// The checked claim's time-window measure: the probability or mean bound
/// and the watch.
pub(super) struct WindowClaim<'a> {
    pub(super) bound: Bound,
    pub(super) mean: bool,
    pub(super) watch: WindowWatch<'a>,
}

/// The time-window measure of `claim` on the digital grid `scale`, `None`
/// when the claim is no such measure (FR-204 "Time-window measures").
#[implements("FR-921-AC-38")]
#[implements("FR-204-AC-56")]
pub(super) fn claim_measure(
    claim: &CheckedProbabilisticClaim,
) -> Option<(
    &Rational,
    StatedKind<'_>,
    MeasureReads<'_>,
    StatedBound<'_>,
    bool,
)> {
    fn weighted(
        fraction: &FractionMeasure,
    ) -> Option<(FractionWeight, Option<&Identifier>, &Rational)> {
        match (&fraction.weight(), &fraction.timed_window()) {
            (Some(Weighting::Reward(name)), Some(h)) => {
                Some((FractionWeight::Reward, Some(name), h))
            }
            (Some(Weighting::Delay), Some(h)) => {
                Some((FractionWeight::Delay { scale: 0 }, None, h))
            }
            _ => None,
        }
    }
    fn compared(bound: &Bound, quantile: bool) -> (MeasureComparison, &Rational) {
        match bound {
            Bound::AtMost(c) => (MeasureComparison::Le, c),
            Bound::AtLeast(c) if quantile => (MeasureComparison::Lt, c),
            Bound::AtLeast(c) => (MeasureComparison::Ge, c),
        }
    }
    match &claim.form() {
        ProbForm::Quantile {
            measure:
                BoundedMeasure::Steps {
                    from,
                    until,
                    timed_within: Some(h),
                    ..
                },
            threshold,
            q,
        } => Some((
            h,
            {
                let (op, c) = compared(threshold, true);
                StatedKind::Steps(op, c)
            },
            MeasureReads {
                from: Some(from),
                until: Some(until),
                holds: None,
                reward: None,
            },
            StatedBound::AtLeast(q),
            false,
        )),
        ProbForm::Quantile {
            measure:
                BoundedMeasure::Accumulate {
                    reward,
                    from,
                    until,
                    timed_within: Some(h),
                    ..
                },
            threshold,
            q,
        } => Some((
            h,
            {
                let (op, c) = compared(threshold, true);
                StatedKind::Accumulate(op, c)
            },
            MeasureReads {
                from: Some(from),
                until: Some(until),
                holds: None,
                reward: Some(reward),
            },
            StatedBound::AtLeast(q),
            false,
        )),
        ProbForm::Probability {
            bound,
            event: Event::Compare { measure, bound: c },
        } => match measure {
            BoundedMeasure::Steps {
                from,
                until,
                timed_within: Some(h),
                ..
            } => Some((
                h,
                {
                    let (op, c) = compared(c, false);
                    StatedKind::Steps(op, c)
                },
                MeasureReads {
                    from: Some(from),
                    until: Some(until),
                    holds: None,
                    reward: None,
                },
                StatedBound::Stated(bound),
                false,
            )),
            BoundedMeasure::Accumulate {
                reward,
                from,
                until,
                timed_within: Some(h),
                ..
            } => Some((
                h,
                {
                    let (op, c) = compared(c, false);
                    StatedKind::Accumulate(op, c)
                },
                MeasureReads {
                    from: Some(from),
                    until: Some(until),
                    holds: None,
                    reward: Some(reward),
                },
                StatedBound::Stated(bound),
                false,
            )),
            BoundedMeasure::Fraction(fraction) => {
                let (weight, name, h) = weighted(fraction)?;
                Some((
                    h,
                    StatedKind::Fraction {
                        weight,
                        compare: Some(c),
                    },
                    MeasureReads {
                        from: None,
                        until: None,
                        holds: Some(fraction.predicate()),
                        reward: name,
                    },
                    StatedBound::Stated(bound),
                    false,
                ))
            }
            _ => None,
        },
        ProbForm::MeanOfFraction { bound, fraction } => {
            let (weight, name, h) = weighted(fraction)?;
            Some((
                h,
                StatedKind::Fraction {
                    weight,
                    compare: None,
                },
                MeasureReads {
                    from: None,
                    until: None,
                    holds: Some(fraction.predicate()),
                    reward: name,
                },
                StatedBound::Stated(bound),
                true,
            ))
        }
        _ => None,
    }
}

/// A window measure as the claim states it, borrowed from the claim.
pub(super) enum StatedKind<'c> {
    Steps(MeasureComparison, &'c Rational),
    Accumulate(MeasureComparison, &'c Rational),
    Fraction {
        weight: FractionWeight,
        compare: Option<&'c Bound>,
    },
}

impl StatedKind<'_> {
    /// The query's own measure, its constants copied under the check.
    ///
    /// # Errors
    ///
    /// The check's stop record when a copy reaches a bound.
    fn copy(&self, meter: &ProbabilityCheck<'_>) -> Result<WindowKind, ProbabilityDocumentError> {
        Ok(match self {
            Self::Steps(op, c) => WindowKind::Steps(*op, meter.copy(c)?),
            Self::Accumulate(op, c) => WindowKind::Accumulate(*op, meter.copy(c)?),
            Self::Fraction { weight, compare } => WindowKind::Fraction {
                weight: *weight,
                compare: compare
                    .map(|bound| crate::probability_certificate::copy_bound(bound, meter))
                    .transpose()?,
            },
        })
    }
}

/// A window claim's probability or mean bound, borrowed from the claim: a
/// quantile's `>= q` is stated by its `q`.
#[derive(Clone, Copy)]
pub(super) enum StatedBound<'c> {
    Stated(&'c Bound),
    AtLeast(&'c Rational),
}

impl StatedBound<'_> {
    /// The bound, copied under the check.
    ///
    /// # Errors
    ///
    /// The check's stop record when the copy reaches a bound.
    pub(super) fn copy(
        &self,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Bound, ProbabilityDocumentError> {
        match self {
            Self::Stated(bound) => crate::probability_certificate::copy_bound(bound, meter),
            Self::AtLeast(q) => Ok(Bound::AtLeast(meter.copy(q)?)),
        }
    }
}

/// The predicates and the reward a window measure reads.
pub(super) struct MeasureReads<'a> {
    from: Option<&'a CheckedPredicate>,
    until: Option<&'a CheckedPredicate>,
    holds: Option<&'a CheckedPredicate>,
    reward: Option<&'a Identifier>,
}

/// The claim's window watch on the digital grid `scale`.
#[implements("FR-921-AC-38")]
pub(super) fn window_claim<'a>(
    system: &ModelSystem<'_>,
    claim: &'a CheckedProbabilisticClaim,
    scale: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    storage: &mut u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<WindowClaim<'a>>, ProbabilityDocumentError> {
    let Some((h, stated, reads, bound, mean)) = claim_measure(claim) else {
        return Ok(None);
    };
    let mut kind = stated.copy(meter)?;
    let bound = bound.copy(meter)?;
    if let WindowKind::Fraction {
        weight: FractionWeight::Delay { scale: original },
        ..
    } = &mut kind
    {
        if scale == 0
            || fsl_semantics::check::claim_reads_clock(claim)
            || !matches!(
                super::admission::delays_of(system, claim)?,
                fsl_eval::simulation::model::DelayClass::Given
            )
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        *original = scale;
    }
    let horizon = if matches!(
        kind,
        WindowKind::Fraction {
            weight: FractionWeight::Delay { .. },
            ..
        }
    ) {
        // Rational is reduced: an integral scaled horizon requires its
        // denominator to divide scale. Native arithmetic avoids allocating
        // a temporary duration scalar during claim authentication.
        // For reduced n/d and integral H = n * scale / d, d divides
        // scale. Thus H fitting u64 requires both n and d to fit u64.
        // Reject through the same conversion result before to_u64 could
        // initialize a copied large Integer's heap image.
        let destination = |value: &Integer| {
            (value.magnitude_bits() <= u64::from(u64::BITS))
                .then(|| value.to_u64())
                .flatten()
        };
        let numerator = destination(h.numerator()).ok_or(ProbabilityDocumentError::Unsupported)?;
        let denominator =
            destination(h.denominator()).ok_or(ProbabilityDocumentError::Unsupported)?;
        if denominator == 0 || !scale.is_multiple_of(denominator) {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        numerator
            .checked_mul(scale / denominator)
            .ok_or(ProbabilityDocumentError::Unsupported)?
    } else {
        time_units(h, scale).ok_or(ProbabilityDocumentError::Unsupported)?
    };
    let reward = match reads.reward {
        Some(name) => {
            let objective = crate::probability_certificate::reward::objective(
                system, claim, name, limits, cancel, storage, meter,
            )?;
            let model = fsl_foundation::node_wire::node_key_to_json(
                &objective.model,
                meter.bounds(),
                meter.storage(),
            )
            .map_err(|stop| meter.stop_error(stop))?;
            let unit = match &objective.unit {
                None => JsonValue::Null,
                Some(unit) => {
                    let declared = unit
                        .declared_key()
                        .ok_or(ProbabilityDocumentError::Unsupported)?;
                    json!([
                        "declared",
                        fsl_foundation::node_wire::node_key_to_json(
                            declared,
                            meter.bounds(),
                            meter.storage(),
                        )
                        .map_err(|stop| meter.stop_error(stop))?
                    ])
                }
            };
            Some(Rc::new(RewardMember {
                reward: json!([model, name.as_str()]),
                unit,
            }))
        }
        None => None,
    };
    if matches!(
        kind,
        WindowKind::Fraction {
            weight: FractionWeight::Delay { .. },
            ..
        }
    ) {
        // Fund the new Delay query before retaining it in this existing Rc.
        super::super::poll(cancel)?;
        super::reserve_storage(
            storage,
            std::mem::size_of::<WindowQuery>().saturating_add(2 * std::mem::size_of::<usize>()),
            limits,
        )?;
    }
    Ok(Some(WindowClaim {
        bound,
        mean,
        watch: WindowWatch {
            query: Rc::new(WindowQuery { horizon, kind }),
            from: reads.from,
            until: reads.until,
            holds: reads.holds,
            reward_name: reads.reward,
            reward,
            guard: claim.activation().guard(),
            instance: RefCell::new(None),
            undefined: RefCell::new(BTreeSet::new()),
            open: RefCell::new(BTreeMap::new()),
        },
    }))
}

/// The decimal spelling of `value`, written under the check's bounds.
///
/// # Errors
///
/// The check's stop record when the text reaches a bound.
fn decimal(
    value: &Integer,
    meter: &ProbabilityCheck<'_>,
) -> Result<String, ProbabilityDocumentError> {
    Ok(meter.integer_text(value)?.as_str().to_owned())
}

/// FR-196's `[numerator, denominator]` spelling of `value`.
///
/// # Errors
///
/// The check's stop record when the text reaches a bound.
fn rational_json(
    value: &Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<JsonValue, ProbabilityDocumentError> {
    Ok(json!([
        decimal(value.numerator(), meter)?,
        decimal(value.denominator(), meter)?
    ]))
}

impl WindowWatch<'_> {
    fn read(
        &self,
        system: &ModelSystem<'_>,
        binding: Option<&filament_exact::ObjectReference>,
        state: &ModelSimState,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Observed, ProbabilityDocumentError> {
        let present = [self.from, self.until, self.holds];
        let predicates = present.iter().flatten().copied().collect::<Vec<_>>();
        let truths = read_truths(system, &predicates, binding, state, meter)?;
        let mut truths = truths.into_iter();
        let mut next = |read: Option<&CheckedPredicate>| match read {
            Some(_) => truths.next().ok_or(ProbabilityDocumentError::Malformed),
            None => Ok(false),
        };
        Ok(Observed {
            a: next(self.from)?,
            b: next(self.until)?,
            p: next(self.holds)?,
        })
    }

    /// Whether the `on each` guard holds at `state`; true when none is written.
    fn activated(
        &self,
        system: &ModelSystem<'_>,
        binding: Option<&filament_exact::ObjectReference>,
        state: &ModelSimState,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<bool, ProbabilityDocumentError> {
        let (Some(guard), Some(instance)) = (self.guard, self.instance.borrow().clone()) else {
            return Ok(true);
        };
        let readings = system
            .state_predicates_bound(
                state,
                &[(guard, binding, vec![Value::Reference(instance)])],
                &mut meter.ctx_mut(),
            )
            .map_err(|stop| expansion_stop(meter, stop))?;
        match readings.as_slice() {
            [fsl_eval::simulation::model::PredicateReading::True] => Ok(true),
            [fsl_eval::simulation::model::PredicateReading::False] => Ok(false),
            _ => Err(ProbabilityDocumentError::Unsupported),
        }
    }

    /// The state before the guard first holds: a waiting window that no delay
    /// advances.
    fn waiting(&self) -> Phase {
        Phase::Window(Box::new(Keyed {
            window: Window {
                w: 0,
                monitor: Monitor::Waiting,
            },
            pending: true,
            query: Rc::clone(&self.query),
            reward: self.reward.clone(),
        }))
    }

    fn keyed(&self, window: Window) -> Phase {
        Phase::Window(Box::new(Keyed {
            window,
            pending: false,
            query: Rc::clone(&self.query),
            reward: self.reward.clone(),
        }))
    }

    /// Position 0 of `state`.
    pub(super) fn first(
        &self,
        system: &ModelSystem<'_>,
        binding: Option<&filament_exact::ObjectReference>,
        state: &ModelSimState,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<(Phase, u64), ProbabilityDocumentError> {
        if !self.activated(system, binding, state, meter)? {
            return Ok((self.waiting(), 0));
        }
        let seen = self.read(system, binding, state, meter)?;
        Ok((self.keyed(self.query.initial(seen, meter)?), 0))
    }

    /// One delay unit.
    #[implements("FR-196-AC-32", "FR-921-AC-38")]
    pub(super) fn delay(&self, keyed: &Keyed) -> Result<(Phase, u64), ProbabilityDocumentError> {
        if keyed.pending {
            return Ok((self.waiting(), 0));
        }
        let next = self.query.advance(&keyed.window, 1)?;
        let w = next.w;
        Ok((self.keyed(next), w))
    }

    /// The discrete step to `post` whose draw has `rewards`.
    #[implements("FR-204-AC-31")]
    pub(super) fn fire(
        &self,
        system: &ModelSystem<'_>,
        binding: Option<&filament_exact::ObjectReference>,
        keyed: &Keyed,
        post: &ModelSimState,
        rewards: &[(Identifier, Value)],
        meter: &ProbabilityCheck<'_>,
    ) -> Result<(Phase, u64), ProbabilityDocumentError> {
        if keyed.pending {
            if !self.activated(system, binding, post, meter)? {
                return Ok((self.waiting(), 0));
            }
            let seen = self.read(system, binding, post, meter)?;
            return Ok((self.keyed(self.query.initial(seen, meter)?), 0));
        }
        if !keyed.window.open() {
            return Ok((Phase::Window(Box::new(keyed.clone())), keyed.window.w));
        }
        let reward = match self.reward_name {
            None => int(meter, 0)?,
            Some(name) => match rewards.iter().find(|(reward, _)| reward == name) {
                None => int(meter, 0)?,
                Some((_, Value::Integer(value))) => meter.from_integer(value)?,
                Some((_, Value::Quantity(value))) => meter.copy(value.magnitude())?,
                Some(_) => return Err(ProbabilityDocumentError::Unsupported),
            },
        };
        let seen = self.read(system, binding, post, meter)?;
        let next = self.query.fire(&keyed.window, &reward, seen, meter)?;
        let w = next.w;
        Ok((self.keyed(next), w))
    }

    /// Entry into the idle tail.
    pub(super) fn tail(&self, keyed: &Keyed) -> Result<Phase, ProbabilityDocumentError> {
        if keyed.pending {
            return Ok(self.waiting());
        }
        Ok(self.keyed(self.query.tail(&keyed.window)?))
    }
}

impl Keyed {
    #[implements("FR-921-AC-38")]
    pub(super) fn delay_weighted(&self) -> bool {
        self.query.delay_scale().is_some()
    }

    /// Physical duration sums in the original model unit. The window clock
    /// is the denominator's authoritative elapsed-tick counter.
    #[implements("FR-196-AC-32", "FR-920-AC-15", "FR-921-AC-38")]
    pub(super) fn delay_sums(
        &self,
        work: &mut Arithmetic<'_, '_>,
    ) -> Result<Option<(Rational, Rational)>, ProbabilityDocumentError> {
        let Some(scale) = self.query.delay_scale() else {
            return Ok(None);
        };
        let ticks = match self.window.monitor {
            Monitor::DelayCollecting { ticks, .. } if self.window.w < self.query.horizon => ticks,
            Monitor::DelayClosed { ticks } if self.window.w == self.query.horizon => ticks,
            _ => return Err(ProbabilityDocumentError::Malformed),
        };
        if ticks > self.window.w || scale == 0 {
            return Err(ProbabilityDocumentError::Malformed);
        }
        Ok(Some((
            work.ratio(ticks, scale)?,
            work.ratio(self.window.w, scale)?,
        )))
    }

    /// FR-920's monitor member.
    pub(super) fn monitor_json(&self) -> JsonValue {
        let phase = match &self.window.monitor {
            Monitor::Waiting => "inactive",
            Monitor::Counting(_) => "active",
            Monitor::Reached(_) => "complete",
            Monitor::Censored(_) => "censored",
            Monitor::Unactivated => "unactivated",
            Monitor::Collecting { .. } => return json!(["fraction", null, "collecting"]),
            Monitor::Closed { .. } => return json!(["fraction", null, "complete"]),
            Monitor::DelayCollecting { .. } => return json!(["fraction", null, "collecting"]),
            Monitor::DelayClosed { .. } => return json!(["fraction", null, "complete"]),
        };
        json!(["measure", null, phase])
    }

    /// FR-920's accumulator member, in FR-196's encoding.
    ///
    /// # Errors
    ///
    /// `Unsupported` for a member FR-196 does not encode; the check's stop
    /// record when the text reaches a bound.
    #[implements("FR-920-AC-13")]
    pub(super) fn accumulator_json(
        &self,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<JsonValue, ProbabilityDocumentError> {
        let zero;
        let (activated, count): (bool, Option<&Rational>) = match &self.window.monitor {
            Monitor::Waiting | Monitor::Unactivated => {
                zero = int(meter, 0)?;
                (false, Some(&zero))
            }
            Monitor::Counting(count) | Monitor::Reached(count) | Monitor::Censored(count) => {
                (true, count.as_deref())
            }
            Monitor::Collecting { t, total, .. } | Monitor::Closed { t, total } => {
                let reward = self
                    .reward
                    .as_ref()
                    .ok_or(ProbabilityDocumentError::Unsupported)?;
                return Ok(json!([
                    "weighted-fraction",
                    reward.reward,
                    reward.unit,
                    rational_json(t, meter)?,
                    rational_json(total, meter)?
                ]));
            }
            Monitor::DelayCollecting { .. } | Monitor::DelayClosed { .. } => {
                return Err(ProbabilityDocumentError::Unsupported);
            }
        };
        let above = json!(["above-bound"]);
        match &self.query.kind {
            WindowKind::Steps(..) => Ok(json!([
                "steps",
                activated,
                match count {
                    Some(count) => json!(decimal(count.numerator(), meter)?),
                    None => above,
                }
            ])),
            WindowKind::Accumulate(..) => {
                let reward = self
                    .reward
                    .as_ref()
                    .ok_or(ProbabilityDocumentError::Unsupported)?;
                Ok(json!([
                    "reward",
                    activated,
                    reward.reward,
                    reward.unit,
                    match count {
                        Some(count) => rational_json(count, meter)?,
                        None => above,
                    }
                ]))
            }
            WindowKind::Fraction { .. } => Err(ProbabilityDocumentError::Unsupported),
        }
    }
}

/// Whether the window has activated at this product key. The denominator of
/// a conditional quantile pays 1 from this point onward, including while the
/// measure is still open.
#[implements("FR-204-AC-56")]
pub(super) fn activated(keyed: &Keyed) -> bool {
    !keyed.pending
        && !matches!(
            keyed.window.monitor,
            Monitor::Waiting | Monitor::Unactivated
        )
}

/// The value a decided window state pays, as `(payoff, accepting)`; a
/// zero-weight window has no value and is refused (the timed route has no
/// undefined path yet).
#[implements("FR-921-AC-38")]
pub(super) fn settled(
    keyed: &Keyed,
    work: &mut Arithmetic<'_, '_>,
) -> Result<Option<(Rational, bool)>, ProbabilityDocumentError> {
    match keyed.query.payoff_with(&keyed.window, work)? {
        None => Ok(None),
        Some(Payoff::Value(value)) => {
            let accepting = value.numerator() == value.denominator();
            Ok(Some((value, accepting)))
        }
        Some(Payoff::Undefined) => Err(ProbabilityDocumentError::Unsupported),
    }
}

/// Whether a decided window state has no value: a complete weighted fraction
/// of total weight 0 (FSpec FR-407-AC-28).
#[implements("FR-921-AC-38")]
pub(super) fn undefined_payoff(
    keyed: &Keyed,
    work: &mut Arithmetic<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    Ok(matches!(
        keyed.query.payoff_with(&keyed.window, work)?,
        Some(Payoff::Undefined)
    ))
}

/// What an open window state would pay were it a time-lock.
#[implements("FR-921-AC-38")]
pub(super) fn open_payoff(
    keyed: &Keyed,
    work: &mut Arithmetic<'_, '_>,
) -> Result<Payoff, ProbabilityDocumentError> {
    keyed.query.locked_with(&keyed.window, work)
}

/// The time-lock value of an open window state.
#[implements("FR-921-AC-38")]
pub(super) fn locked_value(
    keyed: &Keyed,
    work: &mut Arithmetic<'_, '_>,
) -> Result<(Rational, bool), ProbabilityDocumentError> {
    match keyed.query.locked_with(&keyed.window, work)? {
        Payoff::Value(value) => {
            let accepting = value.numerator() == value.denominator();
            Ok((value, accepting))
        }
        Payoff::Undefined => Err(ProbabilityDocumentError::Unsupported),
    }
}

/// The lock pre-pass (FR-204 "Zero-delay cycles"): every zero-time end
/// component of the checker's own graph with no exit is a time-lock; its
/// members become terminal with their own window state's time-lock value.
fn lock_closed_zero_time_classes(
    graph: &mut CheckerGraph,
    watch: &WindowWatch<'_>,
    terminals: &mut BTreeMap<ProbabilityProductKey, (Rational, bool)>,
    cancel: &Cancel,
    work: &mut GraphWork<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    let meter = work.check;
    let components = end_components(graph, cancel, None, ComponentKind::ZeroTime, work)
        .map_err(|error| graph_failure(work, error))?;
    let open = watch.open.borrow();
    for members in components {
        let inside = members.iter().collect::<BTreeSet<_>>();
        let closed = members.iter().all(|key| {
            graph.states.get(key).is_some_and(|state| {
                state.choices.iter().all(|choice| {
                    choice
                        .iter()
                        .filter(|edge| super::is_positive(&edge.probability))
                        .all(|edge| inside.contains(&edge.target))
                })
            })
        });
        if !closed {
            continue;
        }
        for key in members {
            let value = match open.get(&key) {
                Some(Payoff::Value(value)) => meter.copy(value)?,
                Some(Payoff::Undefined) | None => {
                    return Err(ProbabilityDocumentError::Unsupported)
                }
            };
            let accepting = value == int(meter, 1)?;
            terminals.insert(key.clone(), (value, accepting));
            graph.states.insert(
                key,
                CheckerState {
                    terminal: Some(accepting),
                    choices: Vec::new(),
                },
            );
        }
    }
    Ok(())
}

/// Whether every state of `graph` reaches a terminal state with positive
/// probability under every one of its choices: the least set holding the
/// terminals and every state each of whose choices has a positive edge into
/// it (an attractor). A backward worklist over a predecessor index visits
/// each positive edge once and charges it to the checker's meter. With every
/// choice proper, Bellman equality at each state has one solution on a
/// cyclic graph too (QSL-3672 R4.1).
pub(super) fn absorbing(
    graph: &CheckerGraph,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    let keys: Vec<&ProbabilityProductKey> = graph.states.keys().collect();
    let index: BTreeMap<&ProbabilityProductKey, usize> = keys
        .iter()
        .enumerate()
        .map(|(at, key)| (*key, at))
        .collect();
    // Each state's choices not yet known to reach the set, and for each state
    // the (state, choice) pairs with a positive edge into it.
    let mut open = vec![0_usize; keys.len()];
    let mut entered: Vec<Vec<bool>> = Vec::with_capacity(keys.len());
    let mut predecessors: Vec<Vec<(usize, usize)>> = vec![Vec::new(); keys.len()];
    let mut work = Vec::new();
    for (at, state) in graph.states.values().enumerate() {
        entered.push(vec![false; state.choices.len()]);
        if state.terminal.is_some() {
            work.push(at);
            continue;
        }
        open[at] = state.choices.len();
        for (choice, edges) in state.choices.iter().enumerate() {
            super::charge_work(
                meter,
                cancel,
                u64::try_from(edges.len()).unwrap_or(u64::MAX),
            )?;
            for edge in edges
                .iter()
                .filter(|edge| super::is_positive(&edge.probability))
            {
                let target = *index
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                predecessors[target].push((at, choice));
            }
        }
    }
    let mut absorbed = vec![false; keys.len()];
    for at in &work {
        absorbed[*at] = true;
    }
    let mut count = work.len();
    while let Some(target) = work.pop() {
        super::charge_work(
            meter,
            cancel,
            u64::try_from(predecessors[target].len()).unwrap_or(u64::MAX),
        )?;
        for &(state, choice) in &predecessors[target] {
            if absorbed[state] || entered[state][choice] {
                continue;
            }
            entered[state][choice] = true;
            open[state] -= 1;
            if open[state] == 0 {
                absorbed[state] = true;
                count += 1;
                work.push(state);
            }
        }
    }
    Ok(count == keys.len())
}

/// Validate one of FR-1043's workload-quantile ratio parts against the
/// independently rebuilt timed-window graph. Timed horizons have no
/// position-count rank; their canonical rank is zero, while the time clock
/// and window monitor remain part of each full product key.
#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-204-AC-56", "FR-920-AC-13")]
pub(super) fn check_measure_values(
    source: &CheckerGraph,
    activated: &BTreeSet<ProbabilityProductKey>,
    document: &super::super::measure::MeasureProbabilityDocument,
    payoff: super::super::measure::MeasurePayoffKind,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<
    Result<BTreeMap<ProbabilityProductKey, Rational>, ExactProbabilityCertificateCheck>,
    ProbabilityDocumentError,
> {
    let malformed = || {
        ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::Malformed,
            at: ProbabilityCertificateLocus::Member("values"),
        })
    };
    // Each row's key is compared as written with the rebuilt graph's own
    // FR-920 key, in canonical key order (FR-920-AC-13).
    let keys = document
        .values
        .iter()
        .map(|value| &value.state)
        .collect::<Vec<_>>();
    let keys_match = keys.iter().copied().eq(source.states.keys());
    let ranking_keys_match = document
        .ranking
        .iter()
        .map(|row| &row.0)
        .eq(keys.iter().copied());
    let ranks_zero = document.ranking.iter().all(|(_, rank)| *rank == 0);
    if document.values.len() != source.states.len()
        || !keys_match
        || document.ranking.len() != document.values.len()
        || !ranking_keys_match
        || !ranks_zero
    {
        return Ok(Err(malformed()));
    }
    for row in &document.values {
        super::super::measure::check_value_bits(&row.value, limits.scalar_bits)?;
    }
    let mut graph = super::class_race::copy_graph(source, meter)?;
    if payoff == super::super::measure::MeasurePayoffKind::Activated {
        for (key, state) in &mut graph.states {
            if activated.contains(key) {
                state.terminal = Some(true);
                state.choices.clear();
            }
        }
    } else if payoff != super::super::measure::MeasurePayoffKind::Satisfied {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    if !absorbing(&graph, meter, cancel)? {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let certificate = ExactProbabilityCertificate {
        values: super::super::refutation::copy_values(&document.values, meter)?,
    };
    let mut work = GraphWork::metered(meter);
    let checked = crate::probability_certificate::check_reachability_values(
        &graph,
        &certificate,
        ProbabilityObjective::Workload,
        &Bound::AtLeast(int(meter, 0)?),
        crate::probability_certificate::GraphCycles::CollapseNonprogressive,
        crate::probability_certificate::ValueRelation::Exact,
        cancel,
        &mut work,
    )
    .map_err(|error| graph_failure(&mut work, error))?;
    if !matches!(checked, ExactProbabilityCertificateCheck::Accepted(_)) {
        return Ok(Err(checked));
    }
    let mut values = BTreeMap::new();
    for value in &document.values {
        values.insert(value.state.clone(), meter.copy(&value.value)?);
    }
    Ok(Ok(values))
}

/// A graph-check refusal the window check reports as typed `unsupported`
/// (FR-204's known gaps), never as an engine fault.
fn unsupported_graph(error: ExactProbabilityGraphError) -> ProbabilityDocumentError {
    match error {
        ExactProbabilityGraphError::Cancelled(cause) => ProbabilityDocumentError::Cancelled(cause),
        ExactProbabilityGraphError::Cycle
        | ExactProbabilityGraphError::UnsupportedClaimForm
        | ExactProbabilityGraphError::ExpansionRefused => ProbabilityDocumentError::Unsupported,
        other => ProbabilityDocumentError::Graph(other),
    }
}

/// A graph pass's failure, with the meter's own refusal where a charge
/// stopped it.
pub(super) fn graph_failure(
    work: &mut GraphWork<'_, '_>,
    error: ExactProbabilityGraphError,
) -> ProbabilityDocumentError {
    work.spent
        .take()
        .unwrap_or_else(|| unsupported_graph(error))
}

/// The checker's own graph of a time-window measure under its admitted scheduler,
/// after the lock pre-pass, with each terminal's payoff.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[implements("FR-204-AC-52", "FR-204-AC-57", "FR-875-AC-11")]
pub(super) fn rebuild(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    measure: &WindowClaim<'_>,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    limits: ProbabilityDocumentLimits,
    activation: Option<&filament_exact::ObjectReference>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    starts: Option<&[fsl_eval::simulation::model::TimedState]>,
    binding_override: Option<&filament_exact::ObjectReference>,
) -> Result<
    (
        CheckerGraph,
        BTreeMap<ProbabilityProductKey, (Rational, bool)>,
        BTreeSet<ProbabilityProductKey>,
    ),
    ProbabilityDocumentError,
> {
    if !claim.fairness().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let binding = match binding_override {
        Some(binding) => Some(binding.clone()),
        None => claim_binding(system, claim, meter.bounds(), meter.storage())
            .map_err(|_| ProbabilityDocumentError::Unsupported)?
            .map(|binding| binding.reference),
    };
    *measure.watch.instance.borrow_mut() = activation.cloned();
    let watch = Watch::Window(&measure.watch);
    let mut terminals = BTreeMap::new();
    let mut activated = BTreeSet::new();
    let mut graph = enumerate_digital_deadline(
        system,
        timed,
        claim,
        binding.as_ref(),
        starts,
        &watch,
        measure.watch.query.horizon,
        scale,
        limits,
        cancel,
        meter,
        storage,
        &mut terminals,
        &mut activated,
        None,
    )?;
    lock_closed_zero_time_classes(
        &mut graph,
        &measure.watch,
        &mut terminals,
        cancel,
        &mut GraphWork::metered(meter),
    )?;
    // One activation's window product (FR-196): the key also carries the
    // instance and activation phase members, as the producer writes them.
    let unbound = claim.activation().is_each() && claim.over().is_none();
    let instance = activation.or(binding_override.filter(|_| unbound));
    if let Some(activation) = instance {
        let rekey = |key: &ProbabilityProductKey| {
            let phase = key_activation_phase(key).map_err(ProbabilityDocumentError::Graph)?;
            let key = if unbound {
                unbind_key(key).map_err(ProbabilityDocumentError::Graph)?
            } else {
                key.clone()
            };
            activation_key(&key, activation, phase).map_err(ProbabilityDocumentError::Graph)
        };
        rekey_graph(&mut graph, &rekey)?;
        terminals = terminals
            .into_iter()
            .map(|(key, terminal)| Ok((rekey(&key)?, terminal)))
            .collect::<Result<_, ProbabilityDocumentError>>()?;
        activated = activated.iter().map(&rekey).collect::<Result<_, _>>()?;
    }
    Ok((graph, terminals, activated))
}

/// Every key of `graph`, read through `rekey`.
pub(super) fn rekey_graph(
    graph: &mut CheckerGraph,
    rekey: &dyn Fn(
        &ProbabilityProductKey,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
) -> Result<(), ProbabilityDocumentError> {
    let mut states = BTreeMap::new();
    for (key, mut state) in std::mem::take(&mut graph.states) {
        for choice in &mut state.choices {
            for edge in choice {
                edge.target = rekey(&edge.target)?;
            }
        }
        states.insert(rekey(&key)?, state);
    }
    graph.states = states;
    graph.initial = rekey(&graph.initial)?;
    graph.initial_states = std::mem::take(&mut graph.initial_states)
        .iter()
        .map(rekey)
        .collect::<Result<_, ProbabilityDocumentError>>()?;
    graph.scheduler_actions = std::mem::take(&mut graph.scheduler_actions)
        .into_iter()
        .map(|(key, actions)| Ok((rekey(&key)?, actions)))
        .collect::<Result<_, ProbabilityDocumentError>>()?;
    if let Some(actions) = graph.actions_by_state.take() {
        graph.actions_by_state = Some(
            actions
                .into_iter()
                .map(|(key, actions)| Ok((rekey(&key)?, actions)))
                .collect::<Result<_, ProbabilityDocumentError>>()?,
        );
    }
    Ok(())
}

/// A key of one activation's window product (FR-196): the binding member null
/// (the instance is the evaluation binding, not a key binding), the instance member
/// `instance`, and the phase (`Active` when `activating`, else read from the monitor).
pub(super) fn instance_window_key(
    key: &ProbabilityProductKey,
    instance: &filament_exact::ObjectReference,
    activating: bool,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let phase = if activating {
        crate::ActivationPhase::Active
    } else {
        key_activation_phase(key).map_err(ProbabilityDocumentError::Graph)?
    };
    let key = unbind_key(key).map_err(ProbabilityDocumentError::Graph)?;
    activation_key(&key, instance, phase).map_err(ProbabilityDocumentError::Graph)
}

/// `key` with its binding member null: an `on each` claim with no `over` has
/// no binding of its own (FR-196), only the instance member.
fn unbind_key(
    key: &ProbabilityProductKey,
) -> Result<ProbabilityProductKey, ExactProbabilityGraphError> {
    let mut product: serde_json::Value = serde_json::from_slice(key.as_bytes())
        .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
    *product
        .get_mut(1)
        .ok_or(ExactProbabilityGraphError::InvalidDigitalKey)? = serde_json::Value::Null;
    let bytes = fsl_foundation::canonical_json::encode(&product)
        .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

/// The activation phase of an ordinary key of an `on each` window claim.
/// FR-196 "Activation of an `on each` instance" starts an instance waiting
/// with its monitor and accumulator at their pre-read position-zero control;
/// it does not spell the key member. That a waiting key carries a null monitor
/// member, and an active one a monitor, is the convention the producer
/// (`digital.rs` `truths_at`/`key_of`) and this replay graph share.
pub(super) fn key_activation_phase(
    key: &ProbabilityProductKey,
) -> Result<crate::ActivationPhase, ExactProbabilityGraphError> {
    let product: serde_json::Value = serde_json::from_slice(key.as_bytes())
        .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
    let monitor = product
        .get(5)
        .ok_or(ExactProbabilityGraphError::InvalidDigitalKey)?;
    Ok(if monitor.is_null() {
        crate::ActivationPhase::Waiting
    } else {
        crate::ActivationPhase::Active
    })
}

/// FR-196's instance and activation members of a product key: the instance's
/// canonical text and the phase's key spelling.
#[implements("FR-204-AC-52", "FR-204-AC-57", "FR-875-AC-11")]
pub(in crate::probability_certificate) fn activation_members(
    activation: &filament_exact::ObjectReference,
    phase: crate::ActivationPhase,
) -> Result<(serde_json::Value, serde_json::Value), ExactProbabilityGraphError> {
    let text = fsl_eval::simulation::model::reference_canonical_text(activation)
        .map_err(|_| ExactProbabilityGraphError::UnsupportedBinding)?;
    let each: serde_json::Value =
        serde_json::from_str(&text).map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
    Ok((each, serde_json::Value::from(phase.tag())))
}

#[implements("FR-204-AC-52", "FR-204-AC-57", "FR-875-AC-11")]
pub(super) fn activation_key(
    key: &ProbabilityProductKey,
    activation: &filament_exact::ObjectReference,
    phase: crate::ActivationPhase,
) -> Result<ProbabilityProductKey, ExactProbabilityGraphError> {
    let mut product: serde_json::Value = serde_json::from_slice(key.as_bytes())
        .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
    let members = product
        .as_array_mut()
        .ok_or(ExactProbabilityGraphError::InvalidDigitalKey)?;
    let (each, phase) = activation_members(activation, phase)?;
    // FR-196: the instance and activation members of the key. The binding
    // member keeps the claim's `over` binding; the key being read is an
    // ordinary one, with both members null.
    if members.len() < 4 || !members[2].is_null() || !members[3].is_null() {
        return Err(ExactProbabilityGraphError::InvalidDigitalKey);
    }
    members[2] = each;
    members[3] = phase;
    let bytes = fsl_foundation::canonical_json::encode(&product)
        .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

/// The witness of a refuting document under every scheduler, and the relation
/// its kind states between a certified value and the induced chain's.
pub(super) struct Witnessed<'a> {
    rows: &'a [(ProbabilityProductKey, crate::ProductAction)],
    relation: ValueRelation,
}

/// The chain `rows` induces on `graph` from its initial state: one choice at
/// each state it reaches. `None` where a reached state has no row, a row names
/// no choice of its state, or a row names a state the chain never reaches.
fn induced_chain(
    graph: &CheckerGraph,
    rows: &[(ProbabilityProductKey, crate::ProductAction)],
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Option<CheckerGraph>, ProbabilityDocumentError> {
    let mut wanted = BTreeMap::new();
    for (key, action) in rows {
        if wanted.insert(key, action).is_some() {
            return Ok(None);
        }
    }
    let mut states = BTreeMap::new();
    let mut pending = vec![graph.initial.clone()];
    while let Some(key) = pending.pop() {
        super::charge_work(meter, cancel, 1)?;
        if states.contains_key(&key) {
            continue;
        }
        let state = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let choices = if state.terminal.is_some() {
            Vec::new()
        } else {
            let chosen = wanted.remove(&key).and_then(|action| {
                let aliases = graph.scheduler_actions.get(&key)?;
                let index = aliases
                    .iter()
                    .position(|aliases| aliases.contains(action))?;
                state.choices.get(index)
            });
            let Some(choice) = chosen else {
                return Ok(None);
            };
            // An edge of probability 0 reaches nothing the chain holds.
            let mut kept = Vec::new();
            kept.try_reserve_exact(choice.len())
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            pending
                .try_reserve(choice.len())
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            for edge in choice
                .iter()
                .filter(|edge| super::is_positive(&edge.probability))
            {
                pending.push(edge.target.clone());
                kept.push(super::class_race::copy_edge(edge, meter)?);
            }
            vec![kept]
        };
        states.insert(
            key,
            CheckerState {
                terminal: state.terminal,
                choices,
            },
        );
    }
    if !wanted.is_empty() {
        return Ok(None);
    }
    Ok(Some(CheckerGraph {
        initial_states: graph.initial_states.clone(),
        initial: graph.initial.clone(),
        states,
        scheduler_actions: BTreeMap::new(),
        actions_by_state: None,
    }))
}

/// FR-921 items 5 and 6: check a `time-window-measure` document against the
/// checker's own rebuild, its bound being `bound` (the claim's, or a neutral
/// one when only the certified value is wanted). With `witness` the document
/// is checked on the chain the witness induces; `None` means the witness
/// induces no chain that reaches a terminal state with probability 1.
#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-30", "FR-204-AC-33", "FR-204-AC-34", "FR-921-AC-9")]
pub(super) fn check_with(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    document: ProbabilityCertificateDocument,
    timed: &TimedSystem<'_, '_>,
    route: TimedProbabilityRoute,
    scale: u64,
    bound: Option<&Bound>,
    witness: Option<&Witnessed<'_>>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<Option<ExactProbabilityCertificateCheck>, ProbabilityDocumentError> {
    check_with_options(
        system, claim, document, timed, route, scale, bound, witness, limits, cancel, meter,
        storage, None, None,
    )
    .map(|checked| checked.map(|(checked, _)| checked))
}

/// Check the timed-window document and return the independently rebuilt
/// product's initial key for an activation-envelope identity check.
#[implements("FR-204-AC-57")]
#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
pub(super) fn check_with_starts_and_initial(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    document: ProbabilityCertificateDocument,
    timed: &TimedSystem<'_, '_>,
    route: TimedProbabilityRoute,
    scale: u64,
    bound: Option<&Bound>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    starts: Option<&[fsl_eval::simulation::model::TimedState]>,
    binding: Option<&filament_exact::ObjectReference>,
) -> Result<(ExactProbabilityCertificateCheck, ProbabilityProductKey), ProbabilityDocumentError> {
    check_with_options(
        system, claim, document, timed, route, scale, bound, None, limits, cancel, meter, storage,
        starts, binding,
    )?
    .ok_or(ProbabilityDocumentError::ObjectiveMismatch)
}

#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-204-AC-57")]
fn check_with_options(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    document: ProbabilityCertificateDocument,
    timed: &TimedSystem<'_, '_>,
    route: TimedProbabilityRoute,
    scale: u64,
    bound: Option<&Bound>,
    witness: Option<&Witnessed<'_>>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    starts: Option<&[fsl_eval::simulation::model::TimedState]>,
    binding: Option<&filament_exact::ObjectReference>,
) -> Result<
    Option<(ExactProbabilityCertificateCheck, ProbabilityProductKey)>,
    ProbabilityDocumentError,
> {
    let Some(measure) = window_claim(system, claim, scale, limits, cancel, storage, meter)? else {
        return Ok(None);
    };
    if route != TimedProbabilityRoute::Digital {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if !document.ranking.is_empty()
        || document.cyclic_dtmc
        || document.event.is_some()
        || !document.failures.is_empty()
        || document.reward.is_some()
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let rebuilt = rebuild(
        system, claim, &measure, timed, scale, limits, None, cancel, meter, storage, starts,
        binding,
    );
    let (graph, terminals, _) = rebuilt?;
    // A reachable window of total weight 0 has no value: no certificate prices it.
    if !measure.watch.undefined.borrow().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let initial = graph.initial.clone();
    let every = matches!(claim.scheduler(), ProbScheduler::Every);
    // Over every scheduler a `>=` bound reads the minimum and a `<=` bound
    // the maximum (FSpec FR-420 "The race"); a workload states its own.
    let optimization = if every {
        match measure.bound {
            Bound::AtLeast(_) => ProbabilityObjective::Minimum,
            Bound::AtMost(_) => ProbabilityObjective::Maximum,
        }
    } else {
        let residual = graph.states.values().any(|state| state.choices.len() > 1);
        super::workload_objective_for(&measure.bound, residual)
    };
    if document.optimization != optimization {
        return Err(ProbabilityDocumentError::OptimizationMismatch);
    }
    let mut targets = if measure.mean {
        Vec::new()
    } else {
        terminals
            .iter()
            .filter(|(_, (_, accepting))| *accepting)
            .map(|(key, _)| key.clone())
            .collect::<Vec<_>>()
    };
    targets.sort();
    if targets != document.targets {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let bound = bound.unwrap_or(&measure.bound);
    let mut values = document.values;
    let (graph, relation, order) = match witness {
        Some(witness) => {
            let Some(chain) = induced_chain(&graph, witness.rows, meter, cancel)? else {
                return Ok(None);
            };
            // A chain that stays in a component it could leave is the
            // witness's fault, not a time-lock.
            if !absorbing(&chain, meter, cancel)? {
                return Ok(None);
            }
            // The document certifies the chain's states; a key outside the
            // checker's graph stays, to be rejected.
            values.retain(|value| {
                chain.states.contains_key(&value.state) || !graph.states.contains_key(&value.state)
            });
            (
                chain,
                witness.relation,
                crate::probability_certificate::TerminalOrder::Stopping(witness.relation),
            )
        }
        None if every => {
            let relation = ValueRelation::Exact;
            (
                graph,
                relation,
                crate::probability_certificate::TerminalOrder::Stopping(relation),
            )
        }
        None => {
            // QSL-3672 R4.1 step 1: the graph left after the lock pre-pass
            // must be absorbing; a closed class with no terminal is refused,
            // never accepted.
            if !absorbing(&graph, meter, cancel)? {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            (
                graph,
                ValueRelation::Exact,
                crate::probability_certificate::TerminalOrder::Absorbing,
            )
        }
    };
    // Every graph pass of the value check charges the meter.
    let mut work = GraphWork::metered(meter);
    // An event's check collapses components itself; whether every scheduler
    // then stops is this check's.
    if every && witness.is_none() && !measure.mean {
        let components = nonprogressive_end_components(&graph, cancel, None, &mut work)
            .map_err(|error| graph_failure(&mut work, error))?;
        if stops_for_every_scheduler(&graph, &components, cancel, &mut work)
            .map_err(|error| graph_failure(&mut work, error))?
            .is_some()
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    }
    let certificate = ExactProbabilityCertificate { values };
    let objective = super::scheduler_objective(optimization);
    let checked = if measure.mean {
        // A chain has one choice per state, whose expectation is its minimum.
        let objective = match objective {
            ProbabilityObjective::Workload => ProbabilityObjective::Minimum,
            other => other,
        };
        let rewards = terminals
            .into_iter()
            .map(|(key, (value, _))| (key, value))
            .collect();
        crate::probability_certificate::check_exact_terminal_rewards(
            &graph,
            &rewards,
            &certificate,
            objective,
            bound,
            RewardValues::Exact,
            match bound {
                Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
            },
            &BTreeSet::new(),
            order,
            cancel,
            &mut work,
        )
    } else {
        crate::probability_certificate::check_reachability_values(
            &graph,
            &certificate,
            objective,
            bound,
            crate::probability_certificate::GraphCycles::CollapseNonprogressive,
            relation,
            cancel,
            &mut work,
        )
    };
    checked
        .map_err(|error| graph_failure(&mut work, error))
        .map(|checked| Some((checked, initial)))
}

/// FR-923's path-set replay of a refuted time-window event (`probability op
/// θ [M op c]` or `[fraction ... op θ']`) on the checker's own rebuild, as
/// the deadline replay prices its paths. The keys price the path set; the
/// stated delays must also reach those keys in one concrete run.
#[implements("FR-204-AC-38")]
pub(in crate::probability_certificate) fn replay(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &crate::probability_certificate::ProbabilisticCounterexample,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<
    crate::probability_certificate::ProbabilityWitnessReplay,
    crate::probability_certificate::ProbabilityWitnessError,
> {
    use crate::probability_certificate::{
        ProbabilityWitnessError as Error, ProbabilityWitnessReplay as Replay,
    };
    let unsupported = || Error::Graph(ExactProbabilityGraphError::UnsupportedClaimForm);
    let from_document = |error: ProbabilityDocumentError| match error {
        ProbabilityDocumentError::Limit { limit, bound, .. } => Error::Limit {
            limit: limit.model_limit(),
            value: bound,
        },
        ProbabilityDocumentError::Cancelled(cause) => {
            Error::Graph(ExactProbabilityGraphError::Cancelled(cause))
        }
        ProbabilityDocumentError::Graph(error) => Error::Graph(error),
        error @ (ProbabilityDocumentError::Stopped(_)
        | ProbabilityDocumentError::Kernel(_)
        | ProbabilityDocumentError::Build(_)) => Error::from(error),
        _ => unsupported(),
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&document_limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let timed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx())
            .map_err(|refusal| from_document(super::timed_refusal(meter, refusal)))?;
        let route =
            super::admission::certificate_route(system, &timed, claim, document_limits, cancel)
                .map_err(from_document)?;
        if route != TimedProbabilityRoute::Digital {
            return Err(unsupported());
        }
        let scale =
            super::certificate_scale(system, &timed, claim, route).map_err(from_document)?;
        let mut storage = 0;
        let measure = window_claim(
            system,
            claim,
            scale,
            document_limits,
            cancel,
            &mut storage,
            meter,
        )
        .map_err(from_document)?
        .ok_or_else(unsupported)?;
        if measure.mean {
            return Err(unsupported());
        }
        let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
            .map_err(|_| unsupported())?
            .map(|binding| binding.reference);
        if binding != witness.binding {
            return Err(Error::Refused);
        }
        let activation = match claim.activation().value_type() {
            None if witness.instance.is_none() => None,
            Some(value_type) => {
                let Some(instance) = witness.instance.as_ref() else {
                    return Err(Error::Refused);
                };
                let filament_exact::ValueType::Reference(object) = value_type else {
                    return Err(Error::Refused);
                };
                // A stop is the check's stop; any other refusal leaves the
                // instance unknown.
                let members = match system.instances(value_type, meter.bounds(), meter.storage()) {
                    Ok(members) => members,
                    Err(fsl_eval::simulation::NotSimulated::Stopped(stop)) => {
                        return Err(from_document(meter.stop_record_error(stop)));
                    }
                    Err(_) => return Err(Error::Refused),
                };
                let mut known = false;
                for member in &members {
                    let written = system
                        .written_reference(object.clone(), member, meter.bounds(), meter.storage())
                        .map_err(|stop| from_document(meter.stop_record_error(stop)))?;
                    if written.is_ok_and(|reference| &reference == instance) {
                        known = true;
                        break;
                    }
                }
                if !known {
                    return Err(Error::Refused);
                }
                Some(instance.clone())
            }
            _ => return Err(Error::Refused),
        };
        let (graph, _, _) = rebuild(
            system,
            claim,
            &measure,
            &timed,
            scale,
            document_limits,
            activation.as_ref(),
            cancel,
            meter,
            &mut storage,
            None,
            None,
        )
        .map_err(from_document)?;
        if !measure.watch.undefined.borrow().is_empty() {
            return Err(unsupported());
        }
        let scheduler = super::timed_scheduler_choices(&graph, witness)?;
        if witness.initial_key != graph.initial {
            return Err(Error::Refused);
        }
        let failing = matches!(measure.bound, Bound::AtLeast(_));
        let threshold = match &measure.bound {
            Bound::AtMost(threshold) => meter.copy(threshold)?,
            Bound::AtLeast(threshold) => meter.sub(&int(meter, 1)?, threshold)?,
        };
        let sequences: Vec<Vec<ProbabilityProductKey>> = witness
            .paths
            .iter()
            .map(|path| {
                path.steps
                    .iter()
                    .map(|step| step.post_key.clone())
                    .collect()
            })
            .collect();
        let Some((kept, mass)) = super::price_witness_paths(
            &graph,
            &scheduler,
            failing,
            &threshold,
            &sequences,
            // These paths are not run concretely, so nothing beyond their keys
            // is checked to tell two of them apart.
            &mut |_, _| Ok(false),
            limits.max_rational_bits,
            cancel,
            meter,
        )?
        else {
            return Ok(Replay::Parity);
        };
        let subject = super::run::RunSubject {
            system,
            timed: &timed,
            claim,
            binding: binding.as_ref(),
            activation_binding: activation.as_ref(),
            route,
            grid: scale,
            bound: measure.watch.query.horizon,
            window_horizon: Some(measure.watch.query.horizon),
            steps: super::run::steps_watch(claim),
        };
        if !super::run::paths_run(&subject, witness, &kept, cancel, meter).map_err(from_document)? {
            return Ok(Replay::Parity);
        }
        // `kept` is ascending, so the kept paths keep the witness's order.
        let mut validated =
            crate::probability_certificate::witness::copy_evidence(witness, system, meter)?;
        let listed = std::mem::take(&mut validated.paths);
        validated.paths = listed
            .into_iter()
            .enumerate()
            .filter(|(index, _)| kept.binary_search(index).is_ok())
            .map(|(_, path)| path)
            .collect();
        Ok(Replay::Reproduced(Box::new(
            crate::probability_certificate::ReproducedProbabilityWitness::reproduced(
                validated, mass,
            ),
        )))
    })
}

/// FSpec FR-407-AC-28 and FR-411 "Undefined evaluation" on the digital window
/// route: the claim reads a complete window of total weight 0, whose fraction
/// is `0/0`. The witness's one path is replayed on the checker's own rebuild:
/// its keys are edges of the graph under the witness scheduler, its last key
/// is a state whose window has no value, and its stated delays run in one
/// concrete run. Returns the path's mass, or `None` when the evidence does not
/// reproduce.
#[implements("FR-204-AC-28")]
pub(in crate::probability_certificate) fn replay_undefined(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &crate::probability_certificate::ProbabilityUndefinedWitness,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<Option<Rational>, crate::probability_certificate::ProbabilityWitnessError> {
    use crate::probability_certificate::ProbabilityWitnessError as Error;
    let unsupported = || Error::Graph(ExactProbabilityGraphError::UnsupportedClaimForm);
    let from_document = |error: ProbabilityDocumentError| match error {
        ProbabilityDocumentError::Limit { limit, bound, .. } => Error::Limit {
            limit: limit.model_limit(),
            value: bound,
        },
        ProbabilityDocumentError::Cancelled(cause) => {
            Error::Graph(ExactProbabilityGraphError::Cancelled(cause))
        }
        ProbabilityDocumentError::Graph(error) => Error::Graph(error),
        error @ (ProbabilityDocumentError::Stopped(_)
        | ProbabilityDocumentError::Kernel(_)
        | ProbabilityDocumentError::Build(_)) => Error::from(error),
        _ => unsupported(),
    };
    let evidence = &witness.path;
    let [path] = evidence.paths.as_slice() else {
        return Err(Error::Refused);
    };
    if claim.activation().is_each() || evidence.instance.is_some() {
        return Err(unsupported());
    }
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&document_limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let timed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx())
            .map_err(|refusal| from_document(super::timed_refusal(meter, refusal)))?;
        let route =
            super::admission::certificate_route(system, &timed, claim, document_limits, cancel)
                .map_err(from_document)?;
        if route != TimedProbabilityRoute::Digital {
            return Err(unsupported());
        }
        let scale =
            super::certificate_scale(system, &timed, claim, route).map_err(from_document)?;
        let mut storage = 0;
        let measure = window_claim(
            system,
            claim,
            scale,
            document_limits,
            cancel,
            &mut storage,
            meter,
        )
        .map_err(from_document)?
        .ok_or_else(unsupported)?;
        let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
            .map_err(|_| unsupported())?
            .map(|binding| binding.reference);
        if binding != evidence.binding {
            return Err(Error::Refused);
        }
        let site = &witness.evaluation.site;
        let steps = u64::try_from(path.steps.len()).unwrap_or(u64::MAX);
        let last = path.steps.last();
        let (_, final_state_key) = match system.state_key(
            last.map_or(&evidence.initial, |step| &step.post),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &meter.ctx(),
        ) {
            Ok(key) => key,
            // A stop is the check's stop; a state the system cannot key is no
            // evidence.
            Err(error) => {
                return match super::state_key_error(meter, error) {
                    ProbabilityDocumentError::Malformed | ProbabilityDocumentError::Unsupported => {
                        Err(Error::Refused)
                    }
                    error => Err(from_document(error)),
                }
            }
        };
        let mut stamp = int(meter, 0)?;
        for step in &path.steps {
            stamp = meter.add(&stamp, &step.elapsed)?;
        }
        if site.locus != crate::UndefinedLocus::FractionValue
            || !matches!(
                witness.evaluation.cause,
                fsl_eval::temporal::UndefinedCause::Kernel(
                    filament_exact::Undefined::DivisionByZero
                )
            )
            || site.position != steps
            || site.state_key != final_state_key
            || site.time.as_ref().is_none_or(|point| point.stamp != stamp)
            || &witness.product_state != last.map_or(&evidence.initial_key, |step| &step.post_key)
        {
            return Ok(None);
        }
        let (graph, _, _) = rebuild(
            system,
            claim,
            &measure,
            &timed,
            scale,
            document_limits,
            None,
            cancel,
            meter,
            &mut storage,
            None,
            None,
        )
        .map_err(from_document)?;
        if !measure
            .watch
            .undefined
            .borrow()
            .contains(&witness.product_state)
            || evidence.initial_key != graph.initial
        {
            return Ok(None);
        }
        let chosen = super::timed_scheduler_choices(&graph, evidence)?;
        let mut at = graph.initial.clone();
        let mut mass = int(meter, 1)?;
        for step in &path.steps {
            let state = graph.states.get(&at).ok_or(Error::Refused)?;
            let choice = match chosen.get(&at) {
                Some(choice) => *choice,
                None if state.choices.len() == 1 => 0,
                None => return Ok(None),
            };
            let edges = state.choices.get(choice).ok_or(Error::Refused)?;
            let mut probability = int(meter, 0)?;
            for edge in edges.iter().filter(|edge| edge.target == step.post_key) {
                probability = meter.add(&probability, &edge.probability)?;
            }
            if meter.le(&probability, &int(meter, 0)?)? {
                return Ok(None);
            }
            mass = meter.mul(&mass, &probability)?;
            at = step.post_key.clone();
        }
        let subject = super::run::RunSubject {
            system,
            timed: &timed,
            claim,
            binding: binding.as_ref(),
            activation_binding: None,
            route,
            grid: scale,
            bound: measure.watch.query.horizon,
            window_horizon: Some(measure.watch.query.horizon),
            steps: super::run::steps_watch(claim),
        };
        // The site's clock valuation is a live valuation the checker's own run of
        // the path reaches at its last position (UE-2): a forged valuation under
        // a true timestamp is refused.
        let mut reached = Vec::new();
        if !super::run::paths_run_clocks(
            &subject,
            evidence,
            &[0],
            cancel,
            meter,
            Some(&mut reached),
        )
        .map_err(from_document)?
            || !site
                .time
                .as_ref()
                .is_some_and(|point| reached.contains(&point.clocks))
        {
            return Ok(None);
        }
        Ok(Some(mass))
    })
}

/// FSpec FR-413 "Subsystem certificate" for a refuted window measure (a
/// `mean of (fraction ...)`, or an event over a cyclic chain). The witness
/// carries a `time-window-measure` document. Under a workload it is that of
/// the chain the workload induces (its residual choices optimised for the
/// bound, as the claim's value is). Under every scheduler it is checked on the
/// chain the witness's scheduler rows induce, and may be `exact`, `lower` for
/// a `<=` claim or `upper` for a `>=` claim. The checker checks the document
/// against its own rebuild and reproduces the refutation when the certified
/// initial value is past the claim's bound.
pub(in crate::probability_certificate) fn replay_subsystem(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &crate::probability_certificate::ProbabilisticCounterexample,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<
    crate::probability_certificate::ProbabilityWitnessReplay,
    crate::probability_certificate::ProbabilityWitnessError,
> {
    use crate::probability_certificate::{
        ProbabilityWitnessError as Error, ProbabilityWitnessReplay as Replay,
    };
    let subsystem = witness.subsystem.as_ref().ok_or(Error::Refused)?;
    let every = matches!(claim.scheduler(), ProbScheduler::Every);
    if !witness.paths.is_empty() || (!every && !witness.scheduler.is_empty()) {
        return Err(Error::Refused);
    }
    let rows = crate::probability_certificate::deterministic_scheduler_rows(&witness.scheduler)?;
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&document_limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut storage = 0;
        // A workload's subsystem is an exact document only.
        let wrapped = if every {
            super::super::value_bounds::unwrap(subsystem.as_bytes(), document_limits, cancel)?
        } else {
            None
        };
        let side = wrapped.as_ref().map(|wrapped| wrapped.side);
        let document = super::super::read_document_profile(
            wrapped
                .as_ref()
                .map_or(subsystem.as_bytes(), |wrapped| wrapped.exact.as_slice()),
            document_limits,
            cancel,
            meter,
            false,
            None,
            &mut storage,
            None,
        )?;
        if document.identity != witness.item {
            return Err(Error::Refused);
        }
        let Some(objective) = document.timed.as_ref() else {
            return Err(ProbabilityDocumentError::MalformedMember("objective").into());
        };
        let timed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx())
            .map_err(|refusal| super::timed_refusal(meter, refusal))?;
        let route =
            super::admission::certificate_route(system, &timed, claim, document_limits, cancel)?;
        let scale = super::certificate_scale(system, &timed, claim, route)?;
        if objective.chain.is_some()
            || objective.form != super::TimedProbabilityForm::TimeWindowMeasure
            || objective.route != route
            || objective.unit != *timed.source().unit_node()
            || objective.scale != scale
        {
            return Err(ProbabilityDocumentError::ObjectiveMismatch.into());
        }
        let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
            .map_err(|_| ProbabilityDocumentError::Unsupported)?
            .map(|binding| binding.reference);
        if binding != witness.binding {
            return Err(Error::Refused);
        }
        let Some((_, _, _, bound, _)) = claim_measure(claim) else {
            return Err(Error::Refused);
        };
        let bound = bound.copy(meter)?;
        // A refutation's bound is on the other side of the value from a proof's:
        // `lower` refutes a `<=` claim and `upper` a `>=` claim.
        if matches!(
            (side, &bound),
            (Some(SubsystemBoundKind::Lower), Bound::AtLeast(_))
                | (Some(SubsystemBoundKind::Upper), Bound::AtMost(_))
        ) {
            return Err(Error::CertificateRejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("kind"),
                },
            ));
        }
        let witnessed = every.then(|| Witnessed {
            rows: &rows,
            relation: ValueRelation::of(side, CertificateRole::Counterpart),
        });
        // The certified value itself is wanted: every value of a fraction or a
        // probability meets `>= 0`, so only the document's own equations decide
        // acceptance.
        let neutral = Bound::AtLeast(int(meter, 0)?);
        let checked = match check_with(
            system,
            claim,
            document,
            &timed,
            route,
            scale,
            Some(&neutral),
            witnessed.as_ref(),
            document_limits,
            cancel,
            meter,
            &mut storage,
        ) {
            Ok(Some(checked)) => checked,
            // The witness induces no chain the document can be checked on.
            Ok(None) => return Ok(Replay::Parity),
            // The document states another objective than the checker's rebuild
            // has: no refutation of this claim.
            Err(ProbabilityDocumentError::OptimizationMismatch) => return Err(Error::Refused),
            Err(error) => return Err(error.into()),
        };
        let value = match checked {
            ExactProbabilityCertificateCheck::Accepted(accepted) => accepted.value,
            ExactProbabilityCertificateCheck::Rejected(rejection) => {
                return Err(Error::CertificateRejected(rejection));
            }
            // A window fraction has a finite value and one initial state.
            _ => return Err(Error::Refused),
        };
        let past = match &bound {
            Bound::AtMost(threshold) => meter.gt(&value, threshold)?,
            Bound::AtLeast(threshold) => meter.lt(&value, threshold)?,
        };
        if !past {
            return Ok(Replay::Parity);
        }
        Ok(Replay::Reproduced(Box::new(
            crate::probability_certificate::ReproducedProbabilityWitness::reproduced(
                crate::probability_certificate::witness::copy_evidence(witness, system, meter)?,
                int(meter, 1)?,
            ),
        )))
    })
}

#[cfg(test)]
mod tests;
