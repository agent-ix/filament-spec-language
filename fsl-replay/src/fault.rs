// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of replay's internal faults.

use filament_semantic_value::catalog::InternalFault as FaultIdentity;
use fsl_foundation::diagnostic::FaultEnvelope;

/// Builds the FSL-owned stable fault identity used by replay submodules.
pub(crate) fn identity(stage: &'static str, invariant: &'static str) -> FaultIdentity {
    FaultIdentity::new(stage, invariant)
}

/// Retains a concrete failure at an FSL boundary while keeping its stable identity.
pub(crate) fn with_source<E>(
    stage: &'static str,
    invariant: &'static str,
    source: E,
) -> FaultEnvelope
where
    E: std::error::Error + Send + Sync + 'static,
{
    FaultEnvelope::with_source(identity(stage, invariant), source)
}

/// Builds a refinement handoff invariant fault in replay's shared fault path.
pub(crate) fn refinement_handoff_fault(invariant: &'static str) -> FaultEnvelope {
    FaultEnvelope::new(identity("refinement-smt-handoff", invariant))
}

/// Retains the concrete parser failure for a malformed refinement handoff.
pub(crate) fn malformed_refinement_handoff<E>(source: E) -> FaultEnvelope
where
    E: std::error::Error + Send + Sync + 'static,
{
    with_source("refinement-smt-handoff", "malformed-input", source)
}

/// Builds a contract-check fault.
pub(crate) fn contract(invariant: &'static str) -> FaultIdentity {
    identity("contract-check", invariant)
}
