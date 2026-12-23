// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-facing settlement failures carried by certificate verification.

use crate::certificate::closure::CertificateRejection;
use crate::execute::refusal::{ReplayAllocation as _, ReplayRefusal};
use filament_exact::Stop;
use fsl_eval::simulation::ExpansionFailure;
use fsl_foundation::budget::OutputAdmissionFailure;
use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
use ix_trace_rs::implements;

/// A model-check settlement failure that preserves either the native stop or
/// the complete certificate rejection when request-owned retention is refused.
#[derive(Debug, thiserror::Error)]
pub enum ModelCheckSettlementError {
    /// Native certificate construction stopped before the terminal record.
    #[error("native certificate construction stopped: {0:?}")]
    NativeConstruction(ExpansionFailure),
    /// The original rejection, including its rule and typed locus, could not
    /// be retained under the request's output owner.
    #[error("request output admission refused certificate locus retention: {failure:?}")]
    OutputAdmission {
        /// The original typed rejection returned with its locus intact.
        rejection: CertificateRejection,
        /// The original typed output-admission denial.
        failure: Stop,
    },
    /// The original refinement replay result could not be retained under the
    /// request's output owner.
    #[error("request output admission refused refinement replay retention: {failure:?}")]
    ReplayRetention {
        /// The original replay settlement returned unchanged on denial.
        original: Box<RefinementTraceSettlement>,
        /// The original typed output-admission denial.
        failure: Stop,
    },
    /// Replay could not materialize its request-owned output and did not
    /// produce a terminal result.
    #[error("replay output materialization failed: {0}")]
    ReplayMaterialization(Box<ReplayRefusal>),
    /// The shared run-end record could not be retained under the request owner.
    #[error("request output admission refused run-end retention: {failure:?}")]
    RunEndAdmission {
        /// The original typed output-admission denial.
        failure: Stop,
    },
}

impl ModelCheckSettlementError {
    /// Borrow the native replay refusal whose output materialization prevented
    /// settlement, when one did.
    pub fn replay_refusal(&self) -> Option<&ReplayRefusal> {
        match self {
            Self::ReplayMaterialization(refusal) => Some(refusal),
            Self::NativeConstruction(_)
            | Self::OutputAdmission { .. }
            | Self::ReplayRetention { .. }
            | Self::RunEndAdmission { .. } => None,
        }
    }

    /// Borrow the output-admission failure, when settlement stopped because
    /// retained output could not be admitted.
    pub fn admission_failure(&self) -> Option<&OutputAdmissionFailure> {
        match self {
            Self::ReplayMaterialization(refusal) => refusal.output_admission_failure(),
            _ => None,
        }
    }

    /// The kernel stop that prevented retaining a native result.
    pub fn retention_stop(&self) -> Option<&Stop> {
        match self {
            Self::OutputAdmission { failure, .. }
            | Self::ReplayRetention { failure, .. }
            | Self::RunEndAdmission { failure } => Some(failure),
            _ => None,
        }
    }

    /// The original host-allocation request, when settlement preserved one.
    #[implements("FR-286-AC-43")]
    pub fn native_allocation_requested(&self) -> Option<usize> {
        match self {
            Self::NativeConstruction(stop) => stop.allocation_requested(),
            Self::ReplayMaterialization(refusal) => refusal.native_allocation_requested(),
            _ => self
                .retention_stop()
                .and_then(fsl_replay_base::shared_wire::diagnostic::stop_allocation_bytes),
        }
    }
}

impl From<ExpansionFailure> for ModelCheckSettlementError {
    fn from(stop: ExpansionFailure) -> Self {
        Self::NativeConstruction(stop)
    }
}

#[cfg(test)]
mod reference_codec_tests;
#[cfg(test)]
mod reference_resource_tests;
#[cfg(test)]
mod terminal_record_tests;
