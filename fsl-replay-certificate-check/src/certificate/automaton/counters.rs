// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 IV-3's counter construction for interval operators: the state an
//! automaton keeps per occurrence so it never keeps one state per pending
//! next-position obligation for the checker translations that use them.
//!
//! Every counter is a small value type whose `step` consumes one position:
//! whether the occurrence opens an obligation at that position and whether
//! its operand holds there. A counter's meaning is the expansion of IV-3 into
//! nested next-position steps.
//!
//! - For lower bound 0 over an operand with no interval operator, one counter
//!   with `b + 1` values: [`DeadlineCounter`] (`eventually`, `until`: the
//!   earliest open deadline subsumes the later ones) and [`ExtentCounter`]
//!   (`always`, `release`: the furthest required position subsumes the
//!   nearer ones).
//! - A past operator with lower bound 0: [`PastAgeCounter`], the positions
//!   (or, over a protocol subject, the counted steps) since the operand last
//!   held, saturating past `b`.

use thiserror::Error;

/// An `eventually`-style obligation's window closed with its operand false.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[error("an obligation's window closed with its operand false")]
pub(super) struct Expired;

/// An `always`-style obligation's operand was false inside its window.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[error("an operand was false inside an obligation's window")]
pub(super) struct Violated;

/// One input to a checker counted future-counter step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CountedStep {
    /// Whether an obligation opens at this position.
    pub opens: bool,
    /// Whether the counter's operand holds at this position.
    pub operand_holds: bool,
    /// Whether this position advances the counter's window.
    pub counted: bool,
}

/// `eventually[0,b]` and `until[0,b]` over an operand with no interval
/// operator: the earliest open deadline. An obligation opened at position
/// `i` needs the operand at some position in `[i, i + b]`.
///
/// The counter reads a position's step in one of two ways. [`step`](Self::step)
/// takes every step to count (a model subject, ADR-018), so the obligation is
/// lost as soon as the operand is false at the last position of its window.
/// [`step_counted`](Self::step_counted) takes a step that is not counted
/// (ADR-027 PB-3) to stay at the distance of the position before it, so the
/// window outlives that position and the obligation is lost only on the
/// counted step past it.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct DeadlineCounter {
    bound: u64,
    /// The counted steps after the current position that may still
    /// discharge the earliest open obligation; `None` when none is open.
    slack: Option<u64>,
}

impl DeadlineCounter {
    /// A counter with nothing open, for upper bound `bound`.
    pub(super) const fn new(bound: u64) -> Self {
        Self { bound, slack: None }
    }

    /// Whether an obligation is open.
    pub(super) const fn is_pending(self) -> bool {
        self.slack.is_some()
    }

    /// The counted steps after the current position that may still
    /// discharge the earliest open obligation; 0 when none is open.
    pub(super) fn remaining(self) -> u64 {
        self.slack.unwrap_or(0)
    }

    /// The counter after one position whose step counts.
    ///
    /// # Errors
    ///
    /// [`Expired`] when an open obligation's window closes at this position
    /// with the operand false.
    pub(super) fn step(self, opens: bool, operand_holds: bool) -> Result<Self, Expired> {
        let next = self.step_counted(CountedStep {
            opens,
            operand_holds,
            counted: true,
        })?;
        if next.slack == Some(0) {
            Err(Expired)
        } else {
            Ok(next)
        }
    }

    /// The counter after one position whose step `counted` or not.
    ///
    /// # Errors
    ///
    /// [`Expired`] when a counted step passes the window of an open
    /// obligation.
    pub(super) fn step_counted(self, step: CountedStep) -> Result<Self, Expired> {
        let CountedStep {
            opens,
            operand_holds,
            counted,
        } = step;
        if counted && self.slack == Some(0) {
            return Err(Expired);
        }
        if operand_holds {
            return Ok(Self {
                slack: None,
                ..self
            });
        }
        let aged = self.slack.map(|slack| {
            if counted {
                slack.saturating_sub(1)
            } else {
                slack
            }
        });
        let fresh = opens.then_some(self.bound);
        let next = match (aged, fresh) {
            (Some(aged), Some(fresh)) => Some(aged.min(fresh)),
            (aged, None) => aged,
            (None, fresh) => fresh,
        };
        Ok(Self {
            slack: next,
            ..self
        })
    }
}

/// `always[0,b]` and `release[0,b]` over an operand with no interval
/// operator: the furthest required position. An obligation opened at
/// position `i` needs the operand at every position in `[i, i + b]`.
///
/// [`step`](Self::step) takes every step to count, and
/// [`step_counted`](Self::step_counted) reads a step that is not counted
/// (ADR-027 PB-3) as staying at the distance of the position before it, so
/// the operand is still required there.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct ExtentCounter {
    bound: u64,
    /// The counted steps after the current position that still need the
    /// operand; `None` when none does.
    slack: Option<u64>,
}

impl ExtentCounter {
    /// A counter with nothing required, for upper bound `bound`.
    pub(super) const fn new(bound: u64) -> Self {
        Self { bound, slack: None }
    }

    /// Whether some later position still needs the operand.
    pub(super) const fn is_pending(self) -> bool {
        self.slack.is_some()
    }

    /// The counted steps after the current position that still need the
    /// operand; 0 when none does.
    pub(super) fn remaining(self) -> u64 {
        self.slack.unwrap_or(0)
    }

    /// Whether an obligation opened here or open already needs the operand
    /// at the position after a step that `counted` or not.
    pub(super) const fn requires(self, opens: bool, counted: bool) -> bool {
        opens
            || match self.slack {
                None => false,
                Some(slack) => !counted || slack != 0,
            }
    }

    /// The counter after one position whose step counts.
    ///
    /// # Errors
    ///
    /// [`Violated`] when the operand is false at a position an open
    /// obligation requires.
    pub(super) fn step(self, opens: bool, operand_holds: bool) -> Result<Self, Violated> {
        let next = self.step_counted(CountedStep {
            opens,
            operand_holds,
            counted: true,
        })?;
        Ok(if next.slack == Some(0) {
            Self {
                slack: None,
                ..next
            }
        } else {
            next
        })
    }

    /// The counter after one position whose step `counted` or not.
    ///
    /// # Errors
    ///
    /// [`Violated`] when the operand is false at a position an open
    /// obligation requires.
    pub(super) fn step_counted(self, step: CountedStep) -> Result<Self, Violated> {
        let CountedStep {
            opens,
            operand_holds,
            counted,
        } = step;
        if self.requires(opens, counted) && !operand_holds {
            return Err(Violated);
        }
        let carried = match self.slack {
            Some(slack) if !counted => Some(slack),
            Some(slack) => slack.checked_sub(1),
            None => None,
        };
        let fresh = opens.then_some(self.bound);
        Ok(Self {
            slack: carried.max(fresh),
            ..self
        })
    }
}

/// `once[0,b]` and `since[0,b]` (and, over the negated operand,
/// `historically` and `triggered`): the positions since the operand last
/// held, saturating past `b`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct PastAgeCounter {
    bound: u64,
    /// Positions since the operand last held; `None` when it never has or
    /// that is more than `bound` positions ago.
    age: Option<u64>,
}

impl PastAgeCounter {
    /// Seed a closed recurrence from its youngest viable virtual witness.
    pub(super) fn from_age(bound: u64, age: Option<u64>) -> Self {
        Self { bound, age: age.filter(|age| *age <= bound) }
    }

    /// A counter for which the operand has never held, for upper bound
    /// `bound`: the operand reads false before position 0 (ADR-018 IV-2).
    pub(super) const fn new(bound: u64) -> Self {
        Self { bound, age: None }
    }

    /// Whether the operand held within the last `b` positions, the current
    /// one included.
    pub(super) const fn within_bound(self) -> bool {
        self.age.is_some()
    }

    /// Positions since the operand last held, when that is at most `b`.
    pub(super) const fn age(self) -> Option<u64> {
        self.age
    }

    /// The counter after one position.
    #[must_use]
    pub(super) fn step(self, operand_holds: bool) -> Self {
        self.step_counted(operand_holds, true)
    }

    /// The counter after one position reached by a step that `counted` or
    /// not (ADR-027 PB-3). An operand that holds resets the age; otherwise
    /// the age grows by the counted distance of the step, which is nothing
    /// for a step that does not count.
    #[must_use]
    pub(super) fn step_counted(self, operand_holds: bool, counted: bool) -> Self {
        let age = if operand_holds {
            Some(0)
        } else if counted {
            self.age
                .and_then(|age| age.checked_add(1))
                .filter(|age| *age <= self.bound)
        } else {
            self.age
        };
        Self { age, ..self }
    }
}
