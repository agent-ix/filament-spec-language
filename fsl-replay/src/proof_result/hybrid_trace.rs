// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `HybridTrace` FR-450 replays, as data: a solver outcome and an
//! `inconclusive` cause hold it. `hybrid_replay::trace` reads, writes and
//! admits it.

use filament_exact::Rational;
use fsl_semantics::check::ModeIndex;

/// An FR-331 `Interval` of exact rationals, `lower <= upper` once the trace
/// is admitted.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExactInterval {
    /// The lower end, inclusive.
    pub lower: Rational,
    /// The upper end, inclusive.
    pub upper: Rational,
}

impl ExactInterval {
    /// The interval `[lower, upper]`.
    pub fn new(lower: Rational, upper: Rational) -> Self {
        Self { lower, upper }
    }

    /// The one-point interval `[value, value]`.
    pub fn point(value: Rational) -> Self {
        Self {
            lower: value.clone(),
            upper: value,
        }
    }

    /// The point, when `lower` equals `upper`.
    pub fn as_point(&self) -> Option<&Rational> {
        (self.lower == self.upper).then_some(&self.lower)
    }
}

/// One state of a trace: its mode, the time at which it is reached and its
/// enclosure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TraceState {
    /// The mode.
    pub mode: ModeIndex,
    /// Encloses the time, in seconds, at which the state is reached.
    pub time: ExactInterval,
    /// `enclosure[i]` encloses the model's variable `i`.
    pub enclosure: Vec<ExactInterval>,
}

/// The state just before a jump; its mode is the previous state's.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TraceBefore {
    /// Encloses the time of the jump.
    pub time: ExactInterval,
    /// `enclosure[i]` encloses the model's variable `i`.
    pub enclosure: Vec<ExactInterval>,
}

/// One jump of a trace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TraceJump {
    /// The position of the transition taken among the previous state's
    /// mode's transitions.
    pub transition: u64,
    /// The state just before the jump, when the solver reports it.
    pub before: Option<TraceBefore>,
    /// The state the jump reaches.
    pub state: TraceState,
}

/// A path to a possible violation (FR-250 `HybridTrace`, FSpec FR-193
/// "Hybrid trace").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridTrace {
    /// The first state.
    pub start: TraceState,
    /// The jumps, in order.
    pub jumps: Vec<TraceJump>,
    /// The solver's tolerance; `None` reads 0.
    pub delta: Option<Rational>,
    /// The state the last state returns to: 0 for `start`, `k` for the state
    /// of `jumps[k - 1]`.
    pub loop_to: Option<u64>,
    /// The endpoint of the final dwell for a finite trace prefix.
    pub end: Option<TraceBefore>,
}

impl HybridTrace {
    /// The state at position `k`: `start` for 0, the state of `jumps[k - 1]`
    /// otherwise.
    pub fn state(&self, k: usize) -> Option<&TraceState> {
        match k.checked_sub(1) {
            None => Some(&self.start),
            Some(jump) => self.jumps.get(jump).map(|jump| &jump.state),
        }
    }

    /// The number of states: `start` and one per jump.
    pub fn state_count(&self) -> usize {
        self.jumps.len() + 1
    }
}
