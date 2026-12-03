// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded owner-fixture selection shared by corpus execution and parity.

use ix_trace_rs::implements;
use serde_json::Value;

/// The raw plan-root/observation-authority constructor fixture.
pub const PLAN_AUTHORITY: &str = "plan-authority";
/// The raw closed-population count-query constructor fixture.
pub const CLOSED_POPULATION_QUERY: &str = "closed-population-query";

/// Select the intake domain without claiming admission or function execution.
#[implements("FR-1062-AC-4", "FR-1063-AC-4")]
#[ix_trace_rs::string_edge]
pub fn selects(document: &Value) -> bool {
    matches!(
        document.get("fixture").and_then(Value::as_str),
        Some(PLAN_AUTHORITY | CLOSED_POPULATION_QUERY)
    )
}

/// Recognize only the named isolated-caller route, never descriptor admission.
/// The native caller alone decodes original input and validates policy facts.
#[implements("FR-1061-AC-6")]
pub fn selects_i11_manifest(bytes: &[u8]) -> bool {
    std::str::from_utf8(bytes)
        .is_ok_and(|text| text.trim_end_matches('\n') == "refund-fixture/1")
}
