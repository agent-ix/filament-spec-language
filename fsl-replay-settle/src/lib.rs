// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 4: settlement from engine and checker outcomes.

#![forbid(unsafe_code)]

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
#[cfg(test)]
#[path = "../../fsl-replay-spine/src/spine/composition_fixture.rs"]
mod composition_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_config_version.rs"]
mod config_version_fixture;
