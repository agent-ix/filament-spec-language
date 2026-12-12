// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 RC-1 and FSpec FR-379: the failure a refinement counterexample
//! names, and the verdict of one step check (FR-141).

pub use crate::proof_result::refinement_values::Undetermined;
pub(crate) use crate::proof_result::refinement_values::{
    ObservationField, ObservationLabel, RefinementFailure, StepRejection, TerminalSuccessDirection,
};
use crate::proof_result::InconclusiveCause;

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

/// The cause the item settles `inconclusive` with.
pub(crate) fn undetermined_cause(undetermined: &Undetermined) -> InconclusiveCause {
    match undetermined {
        Undetermined::Mapping(_) => InconclusiveCause::MappingUndetermined,
        Undetermined::UndecidedSuccessor => InconclusiveCause::UndecidedSuccessor,
        Undetermined::ProtocolAssumptionNotEstablished(witness) => {
            InconclusiveCause::ProtocolAssumptionNotEstablished((**witness).clone())
        }
    }
}
