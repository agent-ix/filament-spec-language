// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 RC-1 and FSpec FR-379: the failure a refinement counterexample
//! names, and the verdict of one step check (FR-141).

pub use fsl_replay_base::proof_result::refinement_values::Undetermined;
pub(crate) use fsl_replay_base::model_check::counterexample::refinement::{
    ObservationField, ObservationLabel, RefinementFailure, StepRejection, TerminalSuccessDirection,
};

pub(crate) use fsl_replay_base::refinement::failure::vocabulary;
pub use vocabulary::{
    CandidateStep, ProtocolPathNode, ProtocolPathRef, ProtocolTrace, StepResult, StepVerdict, Taken,
};

#[cfg(test)]
use crate::refinement::vocabulary::ProtocolCandidate;
#[cfg(test)]
use fsl_eval::simulation::protocol::ProtocolTransition;
#[cfg(test)]
mod owned_operation_tests;
