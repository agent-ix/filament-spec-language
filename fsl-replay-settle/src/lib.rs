// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 4: settlement from engine and checker outcomes.

pub mod call_replay_context;
pub mod model_check;
pub mod recording_accounting;
pub mod result;
pub mod settle;
pub mod statistical;

#[cfg(test)]
#[path = "../../tests/support/replay_packages.rs"]
mod replay_packages;
#[cfg(test)]
#[path = "../../fsl-replay-certificate-check/src/request/fixture.rs"]
mod request_fixture;
