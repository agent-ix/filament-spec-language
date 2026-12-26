// SPDX-License-Identifier: AGPL-3.0-or-later
//! Projection borrows the request's existing output owner after replay stopped.

use fsl_eval::context::EvalContext;
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_replay::{CauseCodecError, OutcomeDiagnostic, OutcomeItemError};
use fsl_replay_base::proof_result::RetainedOutput;
use ix_trace_rs::implements;

#[implements("FR-237-AC-16")]
#[implements("FSpec-FR-272-AC-16", "FSpec-FR-272-AC-19")]
pub(in super::super) fn readmission_diagnostic(
    stop: &StopRecord,
    ctx: &EvalContext<'_>,
) -> Result<OutcomeDiagnostic, OutcomeItemError> {
    const STAGE: &str = "value-evaluation";
    let setting = stop.setting.unwrap_or_default();
    // FR-272: a storage denial is a nested physical stop with no semantic
    // cause.
    let physical = stop.cause == StopCause::StorageLimit;
    // Map storage, owned field names/scalars and the diagnostic's fixed
    // strings.
    type Details = serde_json::Map<String, serde_json::Value>;
    let bytes = fsl_replay_base::proof_result::shared_storage_bytes::<RetainedOutput<Details>>()
        + 4 * (size_of::<(String, serde_json::Value)>() + 32)
        + size_of::<OutcomeDiagnostic>()
        + 128
        + STAGE.len()
        + setting.len()
        + if physical {
            5 * (size_of::<(String, serde_json::Value)>() + 32) + setting.len() + 64
        } else {
            0
        };
    ctx.bounds().poll().map_err(CauseCodecError::Stopped)?;
    let storage = ctx
        .builder()
        .reserve(filament_exact::length_amount(bytes))
        .map_err(CauseCodecError::Stopped)?;
    let mut details = serde_json::Map::from_iter([(
        "stage".to_owned(),
        serde_json::Value::String(STAGE.to_owned()),
    )]);
    if physical {
        details.insert("physical".to_owned(), physical_stop(stop, setting));
    } else {
        details.insert(
            "setting".to_owned(),
            serde_json::Value::String(setting.to_owned()),
        );
        if let Some(bound) = stop.bound {
            details.insert("limit".to_owned(), serde_json::Value::from(bound));
        }
    }
    // The native catalog spells a resource stop by its record cause; a
    // cancellation has its own code.
    let (code, cause) = match stop.cause {
        StopCause::Cancelled => ("cancelled", Some("caller-cancelled")),
        StopCause::StorageLimit => ("resource_exhausted", None),
        other => ("resource_exhausted", Some(other.as_str())),
    };
    Ok(OutcomeDiagnostic::new(
        cause,
        code,
        None,
        "Task counterexample readmission stopped at its original bound",
    )
    .with_retained_details(RetainedOutput::from_reserved(details, storage)))
}

/// FR-272's physical stop `{class, setting, bound, requested, unit}` of a
/// storage denial. The readmission's owner is retained storage.
fn physical_stop(stop: &StopRecord, setting: &str) -> serde_json::Value {
    let mut fields = serde_json::Map::from_iter([
        ("class".to_owned(), serde_json::Value::from("storage")),
        ("setting".to_owned(), serde_json::Value::from(setting)),
        ("unit".to_owned(), serde_json::Value::from("bytes")),
    ]);
    if let Some(bound) = stop.bound {
        fields.insert("bound".to_owned(), serde_json::Value::from(bound));
    }
    if let Some(needed) = stop.needed {
        let requested = match needed.amount {
            filament_exact::Needed::Exact(amount) | filament_exact::Needed::AtLeast(amount) => {
                serde_json::Value::from(amount)
            }
            filament_exact::Needed::Unrepresentable => serde_json::Value::from("unrepresentable"),
        };
        fields.insert("requested".to_owned(), requested);
    }
    serde_json::Value::Object(fields)
}
