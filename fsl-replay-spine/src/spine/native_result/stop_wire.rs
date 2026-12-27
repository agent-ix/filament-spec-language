// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller policy and the structural occurrence projection for common stops.

use filament_exact::{DecodedStopRecord, Location};
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::runtime_value_path_wire::OccurrenceWire;
use fsl_foundation::serde_object::Object;
use fsl_foundation::source::provenance::occurrence_key;
use fsl_foundation::stop_record::{engine_position, portable_setting, StopCause, StopRecord};
use fsl_foundation::value_wire::ValueWireError;
use serde_json::Value;

use super::{NativeRunReadError, NativeRunResultError};

const STOP_PATH: &str = "disposition.outcome.stop";

pub(super) fn write_clause_stop(
    record: &StopRecord,
    limits: &WireLimits<'_>,
) -> Result<Value, NativeRunResultError> {
    let wire = record
        .try_wire(|at| OccurrenceWire::of(&occurrence_key(at), limits))
        .map_err(|error| match error {
            ValueWireError::Stopped(stop) => {
                let setting = match &stop {
                    filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::WorkspaceLimit { class, .. },
                    ) => fsl_foundation::stop_record::storage_setting(*class),
                    _ => "storage.workspace_bytes",
                };
                NativeRunResultError::from_kernel(stop, setting)
            }
            other => NativeRunReadError::invalid(STOP_PATH, &other.to_string()).into(),
        })?;
    Ok(serde_json::to_value(wire)?)
}

pub(super) fn read_clause_stop(
    input: &Value,
    limits: &WireLimits<'_>,
) -> Result<StopRecord, NativeRunReadError> {
    let mut path = serde_path_to_error::Track::new();
    let decoder = serde_path_to_error::Deserializer::new(input, &mut path);
    let record = DecodedStopRecord::<Object<OccurrenceWire>>::decode(
        decoder,
        |cause, setting, bound, needed| {
            if matches!(cause, StopCause::ValueLimit) || setting == Some("expansion.max_candidates")
            {
                needed.ok_or("bounded evaluation requires the refused measurement")?;
            }
            portable_setting(cause, setting, bound, needed)
        },
        state_or_edge,
    )
    .map_err(|source| {
        let path = stop_member(path.path(), &source);
        let member = format!("{STOP_PATH}{}", path.as_str().replace('/', "."));
        NativeRunReadError::MalformedMember { member, source }
    })?;
    record
        .try_into_native(|Object(at)| {
            let occurrence = at.read(limits)?;
            Location::construct(
                occurrence.node().clone(),
                occurrence.origin().clone(),
                limits.bounds,
                limits.storage,
            )
            .map_err(ValueWireError::Stopped)
        })
        .map_err(|error| match error {
            ValueWireError::Stopped(filament_exact::Stop::Semantic(_)) => {
                NativeRunReadError::invalid(STOP_PATH, "invalid structural stop occurrence")
            }
            ValueWireError::Stopped(stop) => NativeRunReadError::Stopped(stop),
            other => NativeRunReadError::invalid(STOP_PATH, &other.to_string()),
        })
}

pub(super) fn state_or_edge(kind: &str) -> Option<&'static str> {
    match kind {
        "state" => Some("state"),
        "edge" => Some("edge"),
        _ => None,
    }
}

/// Decode a route that has no spelling for a native source location. The
/// callee order and the route position are still part of the stop.
pub(super) fn read_unlocated_stop<'de, D>(
    decoder: D,
    position: impl FnOnce(&str) -> Option<&'static str>,
) -> Result<StopRecord, D::Error>
where
    D: serde::Deserializer<'de>,
{
    DecodedStopRecord::<()>::decode(decoder, portable_setting, position)?.try_into_native(|()| {
        Err(serde::de::Error::custom(
            "stop location must be null on this route",
        ))
    })
}

/// A malformed member of a common stop in a provider result, relative to
/// the stop itself.
#[doc(hidden)]
pub struct ResultEntryStopError {
    /// JSON pointer relative to the stop object.
    pub member: fsl_foundation::diagnostic::JsonPointer,
    /// The original codec refusal.
    pub source: serde_json::Error,
}

/// Read the common stop while retaining provider entry member paths.
#[doc(hidden)]
pub fn read_result_entry_stop(input: &Value) -> Result<StopRecord, ResultEntryStopError> {
    read_unlocated_value(input, engine_position)
}

pub(super) fn read_unlocated_value(
    input: &Value,
    position: impl FnOnce(&str) -> Option<&'static str>,
) -> Result<StopRecord, ResultEntryStopError> {
    let mut track = serde_path_to_error::Track::new();
    let decoder = serde_path_to_error::Deserializer::new(input, &mut track);
    read_unlocated_stop(decoder, position).map_err(|source| ResultEntryStopError {
        member: stop_member(track.path(), &source),
        source,
    })
}

fn stop_member(
    path: serde_path_to_error::Path,
    source: &serde_json::Error,
) -> fsl_foundation::diagnostic::JsonPointer {
    use fsl_foundation::diagnostic::JsonPointer;
    use serde_path_to_error::Segment;

    let mut member = JsonPointer::root();
    for segment in &path {
        member = match segment {
            Segment::Map { key } => member.key(key),
            Segment::Seq { index } => member.key(&index.to_string()),
            _ => member,
        };
    }
    // Serde locates the parent of an unknown or missing member. Exact
    // attaches a member path to errors that depend on multiple fields.
    let detail = source.to_string();
    if let Some(field) = detail
        .strip_prefix("missing field `")
        .or_else(|| detail.strip_prefix("unknown field `"))
        .and_then(|rest| rest.split('`').next())
    {
        member = member.key(field);
    } else if let Some((path, _)) = detail
        .strip_prefix("stop.")
        .and_then(|rest| rest.split_once(':'))
    {
        let path = if detail == "stop.setting: needed unit disagrees with its setting" {
            "needed.unit"
        } else {
            path
        };
        member = path.split('.').fold(JsonPointer::root(), JsonPointer::key);
    }
    member
}
