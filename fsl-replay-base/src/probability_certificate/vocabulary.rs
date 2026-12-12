// SPDX-License-Identifier: AGPL-3.0-or-later
//! The activation phase and the members of a digital product key (FR-196),
//! which the exact-probability engine writes and the certificate checker
//! reads. Nothing here encodes or reads a key.

use serde_json::Value;

use super::MonitorMember;

/// Whether an `on each` instance still waits for its first activating
/// position or has reached it (FR-196 "Canonical probability product key").
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ActivationPhase {
    /// The guard has not yet held for the instance.
    Waiting,
    /// The guard has held at or before this position.
    Active,
}

impl ActivationPhase {
    /// The phase's key spelling.
    pub fn tag(self) -> &'static str {
        match self {
            Self::Waiting => "waiting",
            Self::Active => "active",
        }
    }
}

/// The timed-tail control included in an FR-204 model key.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DigitalTail {
    /// A state that still admits ordinary discrete operations.
    Running,
    /// A selected idle tail before its first positive delay.
    IdleReady,
    /// A selected idle tail after a positive delay.
    IdleDelayed,
    /// A tail-entry state of a region product (FR-196 "Idle tail"): decided,
    /// valued from its key alone, with no successor.
    IdleEntry,
}

/// Internal operations on [`DigitalTail`] used by higher replay layers.
#[doc(hidden)]
pub trait DigitalTailExt: Sized {
    fn tag(self) -> &'static str;
}

impl DigitalTailExt for DigitalTail {
    fn tag(self) -> &'static str {
        match self {
            Self::Running => "running",
            Self::IdleReady => "idle-ready",
            Self::IdleDelayed => "idle-delayed",
            Self::IdleEntry => "idle-entry",
        }
    }
}

/// One admitted digital clock and its checker-derived cap.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DigitalClockKey {
    /// The checked declaring type, field and receiver tuple.
    pub identity: Value,
    /// The clock value in digital units.
    pub value: u64,
    /// The checker-derived saturation cap in digital units.
    pub cap: u64,
}

/// A timed deadline clock and its scaled closed bound.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DigitalDeadlineKey {
    /// The scaled closed deadline bound.
    pub limit: u64,
    /// The current non-resetting deadline clock value.
    pub elapsed: u64,
}

/// The checked semantic components used to encode one digital ProductKey.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DigitalProductKeyInput {
    /// The checked claim's `over` binding, or `None` when there is no binding.
    pub binding: Option<Value>,
    /// The complete non-clock simulation-state form.
    pub discrete: Value,
    /// FR-196's closed time-unit form.
    pub unit: Value,
    /// The positive canonical digital scale.
    pub scale: u64,
    /// Every admitted clock with its checked identity and cap.
    pub clocks: Vec<DigitalClockKey>,
    /// The timed deadline clock, when the checked claim has a deadline.
    pub deadline: Option<DigitalDeadlineKey>,
    /// TS-5 tail control for the state.
    pub tail: DigitalTail,
    /// The checked claim's monitor state, or `None` when it has no monitor.
    pub monitor: Option<MonitorMember>,
    /// The checked claim's exact measure accumulator, if present.
    pub accumulator: Option<Value>,
    /// The actual pending draw control, if present.
    pub pending: Option<Value>,
    /// An elapsed-time measure clock: its window and its value, `None` before
    /// activation (FR-920). Exclusive with `deadline`.
    pub elapsed: Option<(u64, Option<u64>)>,
    /// A time-window measure's window clock: the scaled horizon `H` and the
    /// clock `w`, at most `H + 1` (FR-920). Exclusive with `deadline` and
    /// `elapsed`.
    pub window: Option<(u64, u64)>,
}
