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
    interruption(record).is_some()
}

/// The cancel cause of a stop that interrupted the run, or `None` for a
/// bound.
#[implements("FR-286-AC-5")]
#[must_use]
pub const fn interruption(record: &StopRecord) -> Option<filament_exact::CancelCause> {
    match record.cause {
        StopCause::Deadline => Some(filament_exact::CancelCause::Deadline),
        StopCause::Cancelled => Some(filament_exact::CancelCause::Requested),
        StopCause::ValueLimit
        | StopCause::StorageLimit
        | StopCause::SearchLimit
        | StopCause::LiveFrames
        | StopCause::InputLimit => None,
    }
}

/// The `stage_limit_exceeded` catalog pair of the limit `record` reached: the
/// cause is the kind of the setting it names (FSpec FR-272).
#[implements("FR-255-AC-1")]
#[must_use]
pub fn stage_limit_code(record: &StopRecord) -> crate::diagnostic::CatalogCode {
    let kind = record.setting.and_then(crate::Setting::from_name).map_or(
        crate::diagnostic::LimitKind::StepBudget,
        crate::Setting::kind,
    );
    crate::diagnostic::CatalogCode::new("stage_limit_exceeded", kind.catalog_cause())
}

/// The `storage.*` setting a stop at the live byte bound of `class` names when
/// the route that owns the budget gave it no setting of its own.
#[implements("FR-286-AC-5")]
#[must_use]
pub const fn storage_setting(class: filament_exact::StorageClass) -> &'static str {
    match class {
        filament_exact::StorageClass::Workspace => "storage.workspace_bytes",
        filament_exact::StorageClass::Builder => "storage.builder_bytes",
        filament_exact::StorageClass::Pending => "storage.session_bytes",
        filament_exact::StorageClass::Retained => "storage.retained_bytes",
        filament_exact::StorageClass::Cache => "storage.cache_bytes",
    }
}
