// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain region-key data shared with the exact-probability engine.

use serde_json::Value;

use crate::probability_certificate::monitor_member::MonitorMember;
use crate::probability_certificate::vocabulary::DigitalTail;

/// Where one clock lies, in base units.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClockPlace {
    /// The clock equals the integer; at most the cap minus one.
    Integer(u64),
    /// The clock lies strictly between `integer` and `integer + 1`, at most
    /// the cap minus two below the upper end. `class` is the 1-based rank of
    /// its fractional part among the key's distinct nonzero fractions.
    Open {
        /// The integer part.
        integer: u64,
        /// The fraction class, 1-based.
        class: u32,
    },
    /// The clock is above its largest compared constant: encoded as the cap
    /// with fraction class 0.
    Saturated,
}

/// One model clock in a region key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RegionClock {
    /// The legacy declaring-type/field/receiver triple, or the original
    /// authenticated `clock_place` object under the General projection.
    pub identity: Value,
    /// The clock's cap: its largest compared constant plus one, in base units.
    pub cap: u64,
    /// Where the clock lies.
    pub place: ClockPlace,
}

/// A clock the claim adds: a list in the key type so that step 7 adds no wire
/// change. At most one entry is encodable today.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClaimClock {
    /// Elapsed time since the current General plan; its cap is `bound + 1`.
    Commit {
        /// Least current Given delay, or zero for an all-free plan.
        bound: u64,
        /// The COMMIT clock's joint region place.
        place: ClockPlace,
    },
    /// The never-reset deadline clock; its cap is `limit + 1`.
    Deadline {
        /// The closed deadline bound in base units.
        limit: u64,
        /// Where the clock lies.
        place: ClockPlace,
    },
    /// The elapsed-time measure clock; `None` before activation. Its cap is
    /// `window + 1`.
    Elapsed {
        /// The measure window in base units.
        window: u64,
        /// Where the clock lies, `None` before activation.
        place: Option<ClockPlace>,
    },
}

/// The vertex of the closure of a region a boundary-region key names.
///
/// The coordinates follow the clock entries in input order: the model clocks
/// as listed in the region key, then a deadline or COMMIT claim clock. Each is
/// a count of `ticks_per_unit` ticks per base unit (1 once the corner is a
/// vertex in base units); the key writes the counts as decimal strings.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Corner {
    /// One coordinate per clock entry.
    pub coordinates: Vec<u64>,
    /// Ticks per base unit in which the coordinates are counted.
    pub ticks_per_unit: u64,
}

/// The checked semantic components of one region or boundary-region key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RegionKey {
    /// The checked claim's `over` binding, or `None` when there is no binding.
    pub binding: Option<Value>,
    /// The complete non-clock simulation-state form.
    pub discrete: Value,
    /// FR-196's closed time-unit form.
    pub unit: Value,
    /// The FR-196 LCD scale of the constraint constants.
    pub scale: u64,
    /// Every model clock; the encoder orders them by their identity bytes.
    pub clocks: Vec<RegionClock>,
    /// The clocks the claim adds.
    pub claim_clocks: Vec<ClaimClock>,
    /// TS-5 tail control for the state.
    pub tail: DigitalTail,
    /// The checked claim's monitor state, or `None` when it has no monitor.
    pub monitor: Option<MonitorMember>,
    /// The checked claim's exact measure accumulator, if present.
    pub accumulator: Option<Value>,
    /// The actual pending draw control, if present.
    pub pending: Option<Value>,
    /// The corner, for a boundary-region key; `None` for a region key.
    pub corner: Option<Corner>,
}
