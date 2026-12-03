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
