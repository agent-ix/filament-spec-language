// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 5: replay operation outcome documents.

pub mod outcome;

#[cfg(test)]
#[path = "../../tests/support/outcome_diagnostic.rs"]
mod outcome_diagnostic_fixture;
