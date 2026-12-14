// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 RC-1 and FSpec FR-379: the failure a refinement counterexample
//! names, and the verdict of one step check (FR-141).

pub(crate) use fsl_replay_base::model_check::counterexample::refinement::{
    ObservationField, ObservationLabel, RefinementFailure, StepRejection, TerminalSuccessDirection,
};
pub use fsl_replay_base::proof_result::refinement_values::Undetermined;

pub use fsl_replay_base::certificate::simulation::vocabulary::{
    CandidateStep, ProtocolPathNode, ProtocolPathRef, ProtocolTrace, Taken,
};
pub(crate) use fsl_replay_base::refinement::failure::vocabulary;
pub use vocabulary::{StepResult, StepVerdict};

#[cfg(test)]
use fsl_eval::simulation::protocol::ProtocolTransition;
#[cfg(test)]
use fsl_replay_base::certificate::simulation::vocabulary::ProtocolCandidate;
#[cfg(test)]
mod owned_operation_tests;
