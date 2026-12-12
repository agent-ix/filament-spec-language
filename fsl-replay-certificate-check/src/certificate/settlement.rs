// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-facing settlement failures carried by certificate verification.

use crate::certificate::closure::CertificateRejection;
use crate::execute::refusal::ReplayRefusal;
use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::budget::OutputAdmissionFailure;

/// A model-check settlement failure that preserves either the native stop or
/// the complete certificate rejection when request-owned retention is refused.
#[derive(Debug, thiserror::Error)]
pub enum ModelCheckSettlementError {
    /// Native certificate construction stopped before the terminal record.
    #[error("native certificate construction stopped: {0:?}")]
    NativeConstruction(ExpansionStop),
    /// The original rejection, including its rule and typed locus, could not
    /// be retained under the request's output owner.
    #[error("request output admission refused certificate locus retention: {failure:?}")]
    OutputAdmission {
        /// The original typed rejection returned with its locus intact.
        rejection: CertificateRejection,
        /// The original typed output-admission denial.
        failure: OutputAdmissionFailure,
    },
    /// The original refinement replay result could not be retained under the
    /// request's output owner.
    #[error("request output admission refused refinement replay retention: {failure:?}")]
    ReplayRetention {
        /// The original replay settlement returned unchanged on denial.
        original: Box<RefinementTraceSettlement>,
        /// The original typed output-admission denial.
        failure: OutputAdmissionFailure,
    },
    /// Replay could not materialize its request-owned output and did not
    /// produce a terminal result.
    #[error("replay output materialization failed: {0}")]
    ReplayMaterialization(Box<ReplayRefusal>),
    /// The shared run-end record could not be retained under the request owner.
    #[error("request output admission refused run-end retention: {failure:?}")]
    RunEndAdmission {
        /// The original typed output-admission denial.
        failure: OutputAdmissionFailure,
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
            Self::OutputAdmission { failure, .. }
            | Self::ReplayRetention { failure, .. }
            | Self::RunEndAdmission { failure } => Some(failure),
            Self::ReplayMaterialization(refusal) => refusal.output_admission_failure(),
            Self::NativeConstruction(_) => None,
        }
    }

    /// The original host-allocation request, when settlement preserved one.
    pub fn native_allocation_requested(&self) -> Option<usize> {
        match self {
            Self::NativeConstruction(stop) => stop.allocation_requested,
            Self::ReplayMaterialization(refusal) => match refusal.as_ref() {
                ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested } => {
                    Some(*requested)
                }
                refusal => refusal.native_allocation_requested(),
            },
            Self::OutputAdmission { .. }
            | Self::ReplayRetention { .. }
            | Self::RunEndAdmission { .. } => None,
        }
    }
}

impl From<ExpansionStop> for ModelCheckSettlementError {
    fn from(stop: ExpansionStop) -> Self {
        Self::NativeConstruction(stop)
    }
}

#[cfg(test)]
mod reference_codec_tests;
#[cfg(test)]
mod reference_resource_tests;
#[cfg(test)]
mod terminal_record_tests;
