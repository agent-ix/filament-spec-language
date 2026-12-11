// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142 Outputs (ADR-020 RE-1, RE-4, RE-5): what a refinement's safety
//! phase returns, which FR-144's settlement map settles.
//!
//! The safety half is not a [`crate::ModelCheckOutcome`]: that outcome's
//! `Holds` carries a closure certificate of a temporal clause's product, and
//! a refinement's product has a simulation certificate (FR-149) instead,
//! which [`SafetyOutcome::Holds`] carries.

use crate::proof_result::InconclusiveCause;

mod vocabulary;
pub use vocabulary::{LivenessHalf, RefinementOutcome, SafetyOutcome, SafetyUndecided};

impl SafetyUndecided {
    /// The cause the item settles `inconclusive` with.
    pub fn cause(&self) -> InconclusiveCause {
        match self {
            Self::NoInitialState => InconclusiveCause::NoInitialState,
            Self::Undetermined(undetermined) => undetermined.cause(),
            Self::ProtocolAssumptionNotEstablished(witness) => {
                InconclusiveCause::ProtocolAssumptionNotEstablished((**witness).clone())
            }
        }
    }
}
