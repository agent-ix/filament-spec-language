// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable completion of one fixed native protocol analysis.

use super::project::ProjectionRequest;
use super::realize::RealizabilityRequest;
use super::{AnalysisOutcome, ProtocolAnalysisKey};
use filament_contract_model::CheckedPackageV2;
use filament_exact::Cancel;
use ix_trace_rs::implements;

/// Compare the complete selected declaration without rebuilding a qualified name.
#[implements("FR-289-AC-3")]
pub(super) fn definition_matches(
    package: &CheckedPackageV2,
    protocol: &filament_contract_model::CheckedNodeId,
    definition: Option<&str>,
) -> bool {
    let Some((authority, name)) = definition
        .and_then(|value| value.strip_prefix("ix://"))
        .and_then(|value| value.rsplit_once('/'))
    else {
        return false;
    };
    authority == protocol.package.as_ref()
        && package.resolved_graph().nodes.iter().any(|node| {
            &node.node_id == protocol
                && node.semantic_form.as_ref()
                    == filament_contract_model::ProtocolForm::ProtocolClause.as_wire()
                && node.declaration.as_ref().is_some_and(|declaration| {
                    declaration
                        .qualified_name
                        .iter()
                        .map(AsRef::<str>::as_ref)
                        .eq(name.split("::"))
                })
        })
}

#[derive(Clone, Copy)]
enum OriginalRequest<'r, 'p> {
    Projection(&'r ProjectionRequest),
    Realizability(&'r RealizabilityRequest<'p>),
}

/// An actual fixed native execution, retaining its original checked request.
/// Generic producer observations and stored wire data cannot construct one.
///
/// ```compile_fail,E0599
/// use fsl_replay_engine::protocol_analysis::{ProtocolAnalysisResult, ProtocolAnalysisKey, AnalysisOutcome};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied(key: ProtocolAnalysisKey) {
///     let _ = ProtocolAnalysisResult::new(key, AnalysisOutcome::<(), ()>::Proved(()));
/// }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_replay_engine::protocol_analysis::{ProtocolAnalysisResult, RealizabilityWitness, RealizabilityCounterexample};
/// use fsl_replay_engine::protocol_analysis::realize::RealizabilityOutcome;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observations<'a>(data: RealizabilityOutcome) -> ProtocolAnalysisResult<'a, 'a, RealizabilityWitness, RealizabilityCounterexample> {
///     data.into()
/// }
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
    pub(super) fn projection(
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

    pub(super) fn realizability(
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
