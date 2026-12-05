// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared native finite population document vocabulary (FSpec FR-739).

use serde::Deserialize;
use serde_json::Value;

/// Original request document for a declared finite trace population.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PopulationDocument {
    /// Native document format identity.
    pub format: String,
    /// Qualified record declaration name.
    pub record_type: String,
    /// Authored population closure, `closed` or `open`.
    pub closure: String,
    /// Original traces in document order.
    pub traces: Vec<PopulationTrace>,
}

/// One original identified trace and its native record documents.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PopulationTrace {
    /// Stable trace identity within the population.
    pub identity: String,
    /// Native records in position order.
    pub states: Vec<Value>,
}
