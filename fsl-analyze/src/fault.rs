// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of statistical internal refusals.

use crate::plan::PlanRefusal;
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::StageFailure;
use fsl_replay::statistical::StatisticalRefusal;

/// Builds a statistical-stage fault from its stable invariant name.
pub(crate) fn statistical(invariant: &'static str) -> StatisticalRefusal {
    statistical_identity(InternalFault::new("statistical", invariant))
}

/// Preserves the supplied stable identity as a statistical refusal.
pub(crate) fn statistical_identity(fault: InternalFault) -> StatisticalRefusal {
    StatisticalRefusal::Internal(fault)
}

/// Builds the stable internal refusal used by the verification-plan adapter.
pub(crate) fn plan(site: &'static str) -> StageFailure<PlanRefusal> {
    StageFailure::Fault(InternalFault::new("verification-plan", site))
}

/// Builds the protocol-analysis runtime-invariant report.
pub(crate) fn protocol_analysis_invariant() -> crate::analyze::EngineReport {
    use filament_semantic_value::catalog::CatalogCode;

    crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Failed(CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    )))
}

/// Builds a product fault for the exact-probabilistic analyzer.
pub(crate) fn exact_probability(
    invariant: &'static str,
) -> crate::exact_probabilistic::ProductRefusal {
    crate::exact_probabilistic::ProductRefusal::Internal(InternalFault::new(
        "exact-probabilistic",
        invariant,
    ))
}
