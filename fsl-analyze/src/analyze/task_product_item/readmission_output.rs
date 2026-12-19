// SPDX-License-Identifier: AGPL-3.0-or-later
//! Projection borrows the request's existing output owner after replay stopped.

use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay::{CauseCodecError, OutcomeDiagnostic, OutcomeItemError};
use ix_trace_rs::implements;

#[implements("FR-237-AC-16")]
#[implements("FSpec-FR-272-AC-16", "FSpec-FR-272-AC-19")]
pub(in super::super) fn readmission_diagnostic(
    stop: &StopRecord,
    owner: &mut OutputAdmission,
) -> Result<OutcomeDiagnostic, OutcomeItemError> {
    const STAGE: &str = "value-evaluation";
    let setting = stop.setting.unwrap_or_default();
    // Map storage, owned field names/scalars and the diagnostic's fixed
    // strings.
    let bytes = 4 * (size_of::<(String, serde_json::Value)>() + 32)
        + size_of::<OutcomeDiagnostic>()
        + 128
        + STAGE.len()
        + setting.len();
    owner
        .admit_work(bytes as u64)
        .map_err(CauseCodecError::OutputAdmission)?;
    owner
        .admit_output_materialization(bytes)
        .map_err(CauseCodecError::OutputAdmission)?;
    let mut details = serde_json::Map::from_iter([
        (
            "stage".to_owned(),
            serde_json::Value::String(STAGE.to_owned()),
        ),
        (
            "setting".to_owned(),
            serde_json::Value::String(setting.to_owned()),
        ),
    ]);
    if let Some(bound) = stop.bound {
        details.insert("limit".to_owned(), serde_json::Value::from(bound));
    }
    Ok(OutcomeDiagnostic::new(
        Some("insufficient-next-charge"),
        "resource_exhausted",
        None,
        "Task counterexample readmission stopped at its original bound",
    )
    .with_details(Some(details)))
}
