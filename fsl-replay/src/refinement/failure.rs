// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 RC-1 and FSpec FR-379: the failure a refinement counterexample
//! names, and the verdict of one step check (FR-141).

pub use crate::proof_result::refinement_values::Undetermined;
pub(crate) use crate::proof_result::refinement_values::{
    ObservationField, ObservationLabel, RefinementFailure, StepRejection, TerminalSuccessDirection,
};
use crate::proof_result::InconclusiveCause;

pub(crate) mod vocabulary;
pub use vocabulary::{
    CandidateStep, ProtocolPathNode, ProtocolPathRef, ProtocolTrace, StepResult, StepVerdict, Taken,
};

#[cfg(test)]
use crate::refinement::vocabulary::ProtocolCandidate;
#[cfg(test)]
use fsl_eval::simulation::protocol::ProtocolTransition;
#[cfg(test)]
mod owned_operation_tests;

impl Undetermined {
    /// The cause the item settles `inconclusive` with.
    pub fn cause(&self) -> InconclusiveCause {
        match self {
            Self::Mapping(_) => InconclusiveCause::MappingUndetermined,
            Self::UndecidedSuccessor => InconclusiveCause::UndecidedSuccessor,
            Self::ProtocolAssumptionNotEstablished(witness) => {
                InconclusiveCause::ProtocolAssumptionNotEstablished((**witness).clone())
            }
        }
    }
}
