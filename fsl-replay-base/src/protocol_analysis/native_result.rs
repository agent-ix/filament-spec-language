// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable completion of one fixed native protocol analysis.

use super::vocabulary::AnalysisOutcome;
use super::request::{ProjectionRequest, RealizabilityRequest};
use crate::proof_result::protocol_key::ProtocolAnalysisKey;
use filament_contract_model::CheckedPackageV2;
use filament_exact::Cancel;
use ix_trace_rs::implements;

#[derive(Clone, Copy)]
enum OriginalRequest<'r, 'p> {
    Projection(&'r ProjectionRequest),
    Realizability(&'r RealizabilityRequest<'p>),
}

/// An actual fixed native execution, retaining its original checked request.
/// Generic producer observations and stored wire data cannot construct one.
///
/// ```compile_fail,E0599
/// use fsl_replay_base::protocol_analysis::{ProtocolAnalysisResult, request::ProjectionRequest};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied(key: ProtocolAnalysisKey) {
///     let _ = key;
/// }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_replay_base::protocol_analysis::ProtocolAnalysisResult;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observations() { }
/// ```
#[derive(Debug)]
#[implements("FR-289-AC-3")]
pub struct ProtocolAnalysisResult<'r, 'p, A, C> {
    key: ProtocolAnalysisKey,
    outcome: AnalysisOutcome<A, C>,
    package: &'p CheckedPackageV2,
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
    pub fn projection(
        package: &'p CheckedPackageV2,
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
    pub fn realizability(
        package: &'p CheckedPackageV2,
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
    pub fn package(&self) -> &'p CheckedPackageV2 {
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
