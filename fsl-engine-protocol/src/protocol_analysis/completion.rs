// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable completion of one fixed native protocol analysis.

use filament_contract_model::CheckedPackage as IrCheckedPackage;
use filament_exact::Cancel;
use fsl_replay_base::proof_result::protocol_key::ProtocolAnalysisKey;
use fsl_replay_base::protocol_analysis::request::{ProjectionRequest, RealizabilityRequest};
use fsl_replay_base::protocol_analysis::vocabulary::AnalysisOutcome;
use ix_trace_rs::implements;

#[derive(Clone, Copy)]
enum OriginalRequest<'r, 'p> {
    Projection(&'r ProjectionRequest),
    Realizability(&'r RealizabilityRequest<'p>),
}

/// An actual fixed native execution, retaining its original checked request.
/// Generic producer observations and stored wire data cannot construct one.
///
/// ```compile_fail,E0624
/// use fsl_engine_protocol::protocol_analysis::{
///     AnalysisOutcome, ProjectionRequest, ProtocolAnalysisResult,
///     artifact::vocabulary::ProjectionWitness,
/// };
/// use fsl_replay_base::proof_result::protocol_evidence::ProjectionCounterexample;
/// use fsl_replay_base::proof_result::protocol_key::ProtocolAnalysisKey;
/// use filament_contract_model::CheckedPackage as IrCheckedPackage;
/// use filament_exact::Cancel;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn fabricate<'r, 'p>(
///     package: &'p IrCheckedPackage,
///     request: &'r ProjectionRequest,
///     cancel: &'r Cancel,
///     key: ProtocolAnalysisKey,
///     outcome: AnalysisOutcome<ProjectionWitness, ProjectionCounterexample>,
/// ) {
///     let _ = ProtocolAnalysisResult::projection(package, request, cancel, (key, outcome));
/// }
/// ```
///
/// Converting an issued result into observations does not let a downstream
/// caller reissue them against another request. The producer owns that path.
///
/// ```compile_fail,E0624
/// use fsl_engine_protocol::protocol_analysis::{
///     AnalysisOutcome, ProjectionRequest, ProtocolAnalysisResult,
///     artifact::vocabulary::ProjectionWitness,
/// };
/// use fsl_replay_base::proof_result::protocol_evidence::ProjectionCounterexample;
/// use filament_contract_model::CheckedPackage as IrCheckedPackage;
/// use filament_exact::Cancel;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn reissue<'r, 'p>(
///     result: ProtocolAnalysisResult<'r, 'p, ProjectionWitness, ProjectionCounterexample>,
///     package: &'p IrCheckedPackage,
///     foreign: &'r ProjectionRequest,
///     cancel: &'r Cancel,
/// ) {
///     let observations = result.into_observations();
///     let _ = ProtocolAnalysisResult::projection(package, foreign, cancel, observations);
/// }
/// ```
#[derive(Debug)]
#[implements("FR-289-AC-3")]
pub struct ProtocolAnalysisResult<'r, 'p, A, C> {
    key: ProtocolAnalysisKey,
    outcome: AnalysisOutcome<A, C>,
    package: &'p IrCheckedPackage,
    request: OriginalRequest<'r, 'p>,
    cancel: &'r Cancel,
}

impl std::fmt::Debug for OriginalRequest<'_, '_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::Projection(_) => "Projection(original request)",
            Self::Realizability(_) => "Realizability(original request)",
        })
    }
}

impl<'r, 'p, A, C> ProtocolAnalysisResult<'r, 'p, A, C> {
    /// Retain the original request and the fixed native projection result.
    pub(super) fn projection(
        package: &'p IrCheckedPackage,
        request: &'r ProjectionRequest,
        cancel: &'r Cancel,
        (key, outcome): (ProtocolAnalysisKey, AnalysisOutcome<A, C>),
    ) -> Self {
        Self {
            key,
            outcome,
            package,
            request: OriginalRequest::Projection(request),
            cancel,
        }
    }

    /// Retain the original request and the fixed native realizability result.
    pub(super) fn realizability(
        package: &'p IrCheckedPackage,
        request: &'r RealizabilityRequest<'p>,
        cancel: &'r Cancel,
        (key, outcome): (ProtocolAnalysisKey, AnalysisOutcome<A, C>),
    ) -> Self {
        Self {
            key,
            outcome,
            package,
            request: OriginalRequest::Realizability(request),
            cancel,
        }
    }

    /// The actual structural key selected by native execution.
    pub fn key(&self) -> &ProtocolAnalysisKey {
        &self.key
    }
    /// The native result, without a verdict setter.
    pub fn outcome(&self) -> &AnalysisOutcome<A, C> {
        &self.outcome
    }
    /// The original admitted owner, never a replacement read of equal bytes.
    pub fn package(&self) -> &'p IrCheckedPackage {
        self.package
    }
    /// The original cancellation handle used by this execution.
    pub fn cancel(&self) -> &'r Cancel {
        self.cancel
    }
    /// The original structural projection selection, if this is that analysis.
    pub fn projection_request(&self) -> Option<&'r ProjectionRequest> {
        match self.request {
            OriginalRequest::Projection(request) => Some(request),
            _ => None,
        }
    }
    /// The original subject and strategy selection, if this is that analysis.
    pub fn realizability_request(&self) -> Option<&'r RealizabilityRequest<'p>> {
        match self.request {
            OriginalRequest::Realizability(request) => Some(request),
            _ => None,
        }
    }
    /// Consume this completion into observations; no issuer accepts these data.
    pub fn into_observations(self) -> (ProtocolAnalysisKey, AnalysisOutcome<A, C>) {
        (self.key, self.outcome)
    }
}
