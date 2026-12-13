// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 4: settlement from engine and checker outcomes.

#![forbid(unsafe_code)]

pub mod call_replay_context;
pub mod model_check;
pub mod recording_accounting;
pub mod result;
pub mod settle;
mod settling;
pub use settling::hybrid_plugin_proof_record;
/// A terminal record whose privileged writes belong to settlement.
pub type TerminalRecord<D = fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream> = fsl_replay_base::proof_result::TerminalStorage<settling::Authority, D>;
/// Non-value fields preserving the settlement authority.
pub type TerminalRecordParts<D = fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream> = fsl_replay_base::proof_result::TerminalStorageParts<settling::Authority, D>;
/// A rejected solver report with its original record.
pub type CrossCheckRefused = fsl_replay_base::proof_result::CrossCheckRefused<settling::Authority>;
/// Settled records retained by a backend.
pub type BackendProviderSource = fsl_replay_base::proof_result::BackendProviderSource<settling::Authority>;
/// Envelope retaining the exact settled record owner.
pub type ProofResultEnvelope<'a> = fsl_replay_base::proof_result::ProofResultEnvelope<'a, settling::Authority>;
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
