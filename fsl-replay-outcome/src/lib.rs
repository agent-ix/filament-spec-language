// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 5: replay operation outcome documents.

#![forbid(unsafe_code)]

pub mod outcome;

#[cfg(test)]
#[path = "../../tests/support/outcome_diagnostic.rs"]
mod outcome_diagnostic_fixture;

#[cfg(test)]
#[path = "../../fsl-replay-base/src/proof_result/retention/retention_fixtures.rs"]
mod retention_fixtures;

#[cfg(test)]
#[path = "../../tests/support/replay_execution_composition.rs"]
mod composition_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_execution_core.rs"]
mod replay_execution;
