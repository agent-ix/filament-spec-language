// SPDX-License-Identifier: AGPL-3.0-or-later
//! Re-exports the canonical FR-286 stop record owned by `filament-exact`.

pub use filament_exact::StopRecordWire;
pub use filament_exact::{
    limit_setting, CallFrame, NotAStop, RoutePosition, StopCause, StopClass, StopNeeded,
    StopRecord, StopUnit, DEADLINE_SETTING, LIVE_FRAMES_SETTING,
};

use ix_trace_rs::implements;

/// Whether the stop interrupted the run: a cancel request or the deadline.
/// Every other cause is a bound.
#[implements("FR-286-AC-5")]
#[must_use]
pub const fn is_interruption(record: &StopRecord) -> bool {
    matches!(record.cause.class(), StopClass::Interrupted)
}
