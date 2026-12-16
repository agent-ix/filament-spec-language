// SPDX-License-Identifier: AGPL-3.0-or-later
//! Manifest values that one engine's descriptor or the tie rule reads from
//! another's (ADR-040 D-6).

/// FSpec FR-508: the `operation-contract` check arm's provider identity.
pub const CONTRACT_BACKEND_ID: &str = "contract-checker";

/// FSpec FR-483 "Bounds": the published `check.limits.max_cases` default.
pub use fsl_replay_base::contract_check::vocabulary::CONTRACT_DEFAULT_MAX_CASES;

/// The manifest member that names an engine's method.
pub const METHOD: &str = "method";
