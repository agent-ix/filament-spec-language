// SPDX-License-Identifier: AGPL-3.0-or-later
//! [`ClauseRefusal`] and the carried state's internal fault.

use filament_exact::CancelCause;
use filament_semantic_value::catalog::InternalFault;

use crate::spine::clause::{NativeConstructionFailure, ProgressRefusal};

/// Why a carried clause state refused a call; the state is unchanged.
#[derive(Debug)]
pub enum ClauseRefusal {
    /// The proposed observation exceeded an authored bound and was not accepted.
    PopulationRefused {
        /// The position that did not advance the state.
        position: u64,
        /// The original cardinality refusal.
        refusal: filament_exact::Refusal,
    },
    /// The original physical allocation failure; no partially advanced state is retained.
    NativeConstruction(NativeConstructionFailure),
    /// The caller cancelled the call.
    Cancelled(CancelCause),
    /// A bound, deadline or storage stop met outside an evaluation; the state
    /// is unchanged and the stop establishes nothing.
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
    /// The progress the call asserts contradicts the retained progress
    /// (FR-502).
    Contradiction(Box<ProgressRefusal>),
    /// A state document that is not this clause's closed
    /// `filament.clause-state/1`.
    StateMismatch,
    /// An invariant of the state broke.
    Fault(InternalFault),
}

/// Builds a clause-state internal fault.
pub(super) fn fault(invariant: &'static str) -> ClauseRefusal {
    ClauseRefusal::Fault(fsl_replay_base::fault::identity("clause-state", invariant))
}
