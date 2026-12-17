// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared typed refusal and outcome records for native protocol analysis.

use filament_contract_model::CheckedNodeId;
use filament_exact::CancelCause;
use fsl_eval::simulation::protocol::ProtocolRefusal;
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_package_read::protocol_view::ViewRefusal;
use crate::proof_result::protocol_key::MissingMember;

use super::artifact::vocabulary::ProjectionWitness;
use super::strategy::{RealizabilityCounterexample, RealizabilityWitness};
use super::vocabulary::PremiseRefusal;
use crate::proof_result::protocol_key::ProtocolAnalysisKey;
use crate::spine::protocol_structure::vocabulary::StructureError;
use crate::protocol_analysis::vocabulary::AnalysisOutcome;
use fsl_eval::simulation::ExpansionStop;
use crate::proof_result::protocol_evidence::ProjectionCounterexample;

/// A request the engine refuses before any projection analysis.
#[derive(Debug, thiserror::Error)]
pub enum ProjectionRefusal {
    /// The original owner refused a retained native request copy.
    #[error("projection request copy refused: {0:?}")]
    Retention(filament_exact::ValueFundingError<fsl_foundation::budget::OutputAdmissionFailure>),
    /// The checked native selection differs from its requested binding.
    #[error("projection request binding differs: {0}")]
    Binding(&'static str),
    /// A key member or the assessed-subject root is absent.
    #[error(transparent)]
    Missing(#[from] MissingMember),
    /// The profile word is not a supported profile.
    #[error("invalid_runtime_input/invalid-value: the member `profile` is `{0}`, not `bounded` or `bounded-static`")]
    InvalidProfile(String),
    /// The role is not a role of the clause.
    #[error("invalid_runtime_input/invalid-value: the member `role` names no role of the clause")]
    UnknownRole(CheckedNodeId),
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// Premises (a) and (b) were not built.
    #[error(transparent)]
    Premises(#[from] PremiseRefusal),
    /// The structure contradicts itself: an engine fault, never a result.
    #[error("the protocol structure is inconsistent: {0}")]
    Inconsistent(&'static str),
    /// The structure did not build for a reason other than a run limit.
    #[error(transparent)]
    Structure(StructureError),
    /// The caller cancelled the analysis.
    #[error("the projection was cancelled: {0:?}")]
    Cancelled(CancelCause),
}

/// The settlement of one projection (PA-20).
pub type ProjectionOutcome = (
    ProtocolAnalysisKey,
    AnalysisOutcome<ProjectionWitness, ProjectionCounterexample>,
);

/// A request the engine refuses before any realizability analysis.
#[derive(Debug, thiserror::Error)]
pub enum RealizabilityRefusal<E: std::error::Error + 'static = std::convert::Infallible> {
    /// The selected checked definition differs from the actual native subject.
    #[error("realizability request binding differs: {0}")]
    Binding(&'static str),
    /// The original typed refusal of request-funded observations or witness comparison.
    #[error(transparent)]
    Comparison(E),
    /// A key member or the assessed-subject root is absent.
    #[error(transparent)]
    Missing(#[from] MissingMember),
    /// The strategy profile is not a supported profile.
    #[error("invalid_runtime_input/invalid-value: the member `strategy_profile` is `{0}`, not `bounded` or `bounded-static`")]
    InvalidProfile(String),
    /// A role-knowledge or environment premise holds a fact.
    #[error("invalid_runtime_input/invalid-value: the member `{0}` holds a fact; V1 decides only under a declared-empty set")]
    PremiseFact(&'static str),
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// Premises (a) and (b) were not built.
    #[error(transparent)]
    Premises(#[from] PremiseRefusal),
    /// The subject's model did not admit.
    #[error("the protocol subject's model does not admit: {0:?}")]
    Admission(Box<AdmissionFailure>),
    /// `fsl-eval` refused the subject for a reason other than a construct.
    #[error(transparent)]
    Protocol(ProtocolRefusal),
    /// An expansion stopped: an evaluation broke.
    #[error("the arena expansion stopped: {0:?}")]
    Stopped(ExpansionStop),
    /// A step names a node the linked package does not hold.
    #[error("the step at `{0}` names no node of the linked package")]
    UnnamedNode(String),
    /// The caller cancelled the analysis.
    #[error("the realizability analysis was cancelled: {0:?}")]
    Cancelled(CancelCause),
}

impl<E: std::error::Error + 'static> From<ExpansionStop> for RealizabilityRefusal<E> {
    fn from(stop: ExpansionStop) -> Self {
        Self::Stopped(stop)
    }
}

/// The settlement of one realizability analysis (PA-20).
pub type RealizabilityOutcome = (
    ProtocolAnalysisKey,
    AnalysisOutcome<RealizabilityWitness, RealizabilityCounterexample>,
);

