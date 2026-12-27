// SPDX-License-Identifier: AGPL-3.0-or-later
//! Re-exports the canonical FR-286 stop record owned by `filament-exact`.

pub use filament_exact::StopRecordWire;
pub use filament_exact::{
    limit_setting, CallFrame, NotAStop, RoutePosition, StopCause, StopClass, StopNeeded,
    StopRecord, StopUnit, DEADLINE_SETTING, LIVE_FRAMES_SETTING,
};

use ix_trace_rs::implements;

/// Serialize the common stop for a route that owns a separate source point.
/// Its point locates the stop itself; frame locations use the route's null
/// projection while the callee order and other stop fields are retained.
#[doc(hidden)]
pub fn wire_at<Where: serde::Serialize>(
    record: &StopRecord,
    location: Option<Where>,
) -> Result<serde_json::Map<alloc::string::String, serde_json::Value>, serde_json::Error> {
    let serde_json::Value::Object(mut members) =
        serde_json::to_value(record.wire::<(), _>(|_| ()))?
    else {
        unreachable!("the common stop encoder writes an object");
    };
    members.insert(
        alloc::string::String::from("location"),
        serde_json::to_value(location)?,
    );
    Ok(members)
}

/// Resolve the positions carried by engine and certificate stop producers.
#[doc(hidden)]
pub fn engine_position(kind: &str) -> Option<&'static str> {
    match kind {
        "state" => Some("state"),
        "edge" => Some("edge"),
        "step" => Some("step"),
        "candidate" => Some("candidate"),
        "certificate-box" => Some("certificate-box"),
        "certificate-constraint" => Some("certificate-constraint"),
        "certificate-witness" => Some("certificate-witness"),
        _ => None,
    }
}

/// Validate a portable stop's registered setting and its measured dimension.
#[doc(hidden)]
#[implements("FR-255-AC-82")]
pub fn portable_setting(
    cause: StopCause,
    setting: Option<&str>,
    _bound: Option<u64>,
    needed: Option<StopNeeded>,
) -> Result<Option<&'static str>, &'static str> {
    use crate::diagnostic::LimitKind as StageKind;
    use crate::Setting;
    use filament_exact::LimitKind;

    match (cause, setting) {
        (StopCause::Cancelled, None) => return Ok(None),
        (StopCause::Deadline, Some(DEADLINE_SETTING)) => return Ok(Some(DEADLINE_SETTING)),
        (StopCause::Cancelled | StopCause::Deadline, _) => {
            return Err("invalid interruption setting");
        }
        _ => {}
    }
    let name = setting.ok_or("a configured stop must name its setting")?;
    let (name, expected_cause, unit) = if let Some(kind) = LimitKind::ALL
        .into_iter()
        .find(|kind| limit_setting(*kind) == name)
    {
        (
            limit_setting(kind),
            StopCause::ValueLimit,
            StopUnit::of_limit(kind),
        )
    } else if let Some(known) = Setting::from_name(name) {
        let (cause, unit) = match known {
            Setting::EvaluationDeadlineMs => return Err("deadline setting requires a deadline"),
            Setting::AnalysisPackingWorkspaceBytes => {
                return Err("optional packing workspace does not produce a stop");
            }
            Setting::EvaluationLiveOccurrences => (StopCause::LiveFrames, StopUnit::Frames),
            Setting::ExactProbMaxRationalBits => (StopCause::ValueLimit, StopUnit::Bits),
            Setting::ModelCheckSpillMemoryCeilingBytes
            | Setting::ModelCheckNativePrepareCodeBytes
            | Setting::CertificateCheckMaxWorkingBytes
            | Setting::ZoneCheckMaxZoneBytes
            | Setting::I2ReadStorageBytes => (StopCause::StorageLimit, StopUnit::Bytes),
            // The explicit engine counts visits, which include states and
            // permutation steps as well as edges, under max_transitions.
            Setting::ModelCheckMaxTransitions
            | Setting::ExactProbMaxTransitions
            | Setting::ZoneCheckMaxSymbolicTransitions => (StopCause::SearchLimit, StopUnit::Count),
            _ => match known.kind() {
                StageKind::InputBytes => (StopCause::InputLimit, StopUnit::Bytes),
                StageKind::LogicalStorage => (StopCause::StorageLimit, StopUnit::Bytes),
                StageKind::RationalBits => (StopCause::SearchLimit, StopUnit::Bits),
                StageKind::EdgeCount => (StopCause::SearchLimit, StopUnit::Edges),
                StageKind::OccurrenceCount => (StopCause::SearchLimit, StopUnit::Occurrences),
                _ => (StopCause::SearchLimit, StopUnit::Count),
            },
        };
        (known.name(), cause, unit)
    } else {
        match name {
            "storage.workspace_bytes" => (
                "storage.workspace_bytes",
                StopCause::StorageLimit,
                StopUnit::Bytes,
            ),
            "storage.retained_bytes" => (
                "storage.retained_bytes",
                StopCause::StorageLimit,
                StopUnit::Bytes,
            ),
            "value_check.max_cases" => (
                "value_check.max_cases",
                StopCause::SearchLimit,
                StopUnit::Count,
            ),
            "hybrid.max_boxes" => ("hybrid.max_boxes", StopCause::SearchLimit, StopUnit::Count),
            "hybrid.max_constraints" => (
                "hybrid.max_constraints",
                StopCause::SearchLimit,
                StopUnit::Count,
            ),
            "hybrid.max_witnesses" => (
                "hybrid.max_witnesses",
                StopCause::SearchLimit,
                StopUnit::Count,
            ),
            _ => return Err("unknown stop setting"),
        }
    };
    if cause != expected_cause {
        return Err("stop cause disagrees with its setting");
    }
    if needed.is_some_and(|needed| needed.unit != unit) {
        return Err("needed unit disagrees with its setting");
    }
    Ok(Some(name))
}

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
