// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked-claim validation for the FR-410 statistical result bound.

use serde_json::Value;

use super::{Decision, VerdictBound};
use crate::shared_wire::ProbabilisticBound;

/// Why a statistical result's claim bound could not be trusted.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum StatisticalBoundReadError {
    /// The result has no `bound` member.
    #[error("the statistical result has no bound")]
    Missing,
    /// The `bound` member does not have the FR-413 shape or valid rational
    /// values.
    #[error("the statistical result bound is malformed")]
    Malformed,
    /// The well-formed bound differs from the checked claim.
    #[error("the statistical result bound differs from the checked claim")]
    Mismatch,
}

/// The typed decision and checked claim bound read from one FR-410 verdict.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StatisticalVerdictRead {
    decision: Decision,
    bound: ProbabilisticBound,
}

impl StatisticalVerdictRead {
    /// The measured decision, including the undecided cause when present.
    pub const fn decision(&self) -> Decision {
        self.decision
    }

    /// The typed bound carried by the verdict and matched to the checked claim.
    pub const fn bound(&self) -> &ProbabilisticBound {
        &self.bound
    }
}

/// Why one FR-410 statistical verdict could not be read against its claim.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum StatisticalVerdictReadError {
    /// Its bound is absent, malformed or differs from the checked claim.
    #[error(transparent)]
    Bound(#[from] StatisticalBoundReadError),
    /// The verdict violates the pinned FSpec FR-410 schema.
    #[error("FR-410 schema violation at {pointer}: {message}")]
    Schema {
        /// The JSON pointer of the first invalid member.
        pointer: String,
        /// The schema validator's reason for rejection.
        message: String,
    },
    /// The published FR-410 schema is unavailable or cannot be compiled.
    #[error("the published FR-410 schema could not be loaded: {0}")]
    SchemaDefinition(String),
    /// Temporary TDD marker; removed with the reader implementation.
    #[error("the strict FR-410 reader is not implemented")]
    NotImplemented,
}

/// Strict-read a wire FR-410 verdict against the bound of its checked claim.
///
/// This API decodes only the measured decision and typed claim bound. Callers
/// retain the complete verdict JSON in their `OutcomeDocumentRead` payload.
///
/// # Errors
/// Returns a typed bound refusal, a schema violation, or a schema load error.
pub fn read_statistical_verdict(
    _value: &Value,
    _checked_claim: &VerdictBound,
) -> Result<StatisticalVerdictRead, StatisticalVerdictReadError> {
    Err(StatisticalVerdictReadError::NotImplemented)
}

/// Verify a serialized FR-410 statistical result's `bound` against the
/// bound of the checked claim that requested it.
///
/// This is deliberately a validation step at the result-reading boundary:
/// a well-formed bound is still refused when it names another claim. The
/// input is the verdict object (the value containing `decision`, `bound`,
/// `basis`, and the remaining FR-410 members).
pub fn verify_statistical_result_bound(
    result: &Value,
    checked_claim: &VerdictBound,
) -> Result<(), StatisticalBoundReadError> {
    let bound = result
        .as_object()
        .ok_or(StatisticalBoundReadError::Malformed)?
        .get("bound")
        .ok_or(StatisticalBoundReadError::Missing)?;
    // A `level` on the wrong form is a shape fault, not another claim.
    if bound.get("level").is_some() != checked_claim.level.is_some() {
        return Err(StatisticalBoundReadError::Malformed);
    }
    let written =
        ProbabilisticBound::read(bound).map_err(|_| StatisticalBoundReadError::Malformed)?;
    if written != ProbabilisticBound::from(checked_claim) {
        return Err(StatisticalBoundReadError::Mismatch);
    }
    Ok(())
}
