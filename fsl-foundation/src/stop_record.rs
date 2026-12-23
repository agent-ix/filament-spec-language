// SPDX-License-Identifier: AGPL-3.0-or-later
//! Re-exports the canonical FR-286 stop record owned by `filament-exact`.

pub use filament_exact::{
    limit_setting, CallFrame, InvalidLimit, NotAStop, RoutePosition, StopCause, StopClass, StopNeeded,
    StopRecord, StopUnit, DEADLINE_SETTING, LIVE_FRAMES_SETTING,
};
pub use filament_exact::StopRecordWire;
