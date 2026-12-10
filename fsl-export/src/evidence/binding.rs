// SPDX-License-Identifier: AGPL-3.0-or-later
//! Validate that an admitted evidence package binds to the re-derived export.

use super::settle::SettlementError;
use super::Assembled;
use ix_trace_rs::implements;
use serde_json::Value;

/// Check the obligation record and package assertion against a re-derived
/// export, in the order required by FR-1022.
#[implements(
    "FR-1022-AC-5",
    "FR-1022-AC-6",
    "FR-1022-AC-7",
    "FR-1022-AC-8",
    "FR-1022-AC-9"
)]
pub fn validate_binding(
    assembled: &Assembled,
    obligation: &str,
    package: Option<&Value>,
) -> Result<(), SettlementError> {
    let refuse = |member: &str, reason: String| SettlementError::ExportRequest {
        member: member.to_owned(),
        cause: "invalid-value",
        reason,
    };
    let record = assembled
        .records()
        .iter()
        .find(|record| record.obligation() == obligation);
    match record {
        Some(record) if record.supports_any_target() => {}
        Some(other) => {
            return Err(refuse(
                "/obligation",
                format!(
                    "the export records `{obligation}` as {}, which no target result can support",
                    other.disposition_name()
                ),
            ));
        }
        None => {
            return Err(refuse(
                "/obligation",
                format!("the export holds no record of `{obligation}`"),
            ));
        }
    }
    let canonical = |value: &Value| fsl_foundation::canonical_json::encode(value).ok();
    let derived = canonical(&assembled.export()["package"]);
    if derived.is_none() || derived != package.and_then(canonical) {
        return Err(refuse(
            "/package",
            "the package is not the package this request's export assembles; export again and pass its package member".to_owned(),
        ));
    }
    Ok(())
}
