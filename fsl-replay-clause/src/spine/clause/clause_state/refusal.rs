// SPDX-License-Identifier: AGPL-3.0-or-later
//! [`ClauseRefusal`] and the carried state's internal fault.

use filament_exact::CancelCause;
use filament_semantic_value::catalog::InternalFault;

use fsl_eval::context::EvalContext;
use fsl_eval::temporal::{LetterStop, StreamStop};
use fsl_replay_spine::spine::native_failure::NativeConstructionFailureExt as _;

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
    /// The progress the call asserts contradicts the retained progress
    /// (FR-502).
    Contradiction(Box<ProgressRefusal>),
    /// The observed-position root did not bind its configured event clock.
    ClockBinding {
        /// The selected clause.
        clause: String,
    },
    /// A state document that is not this clause's closed
    /// `filament.clause-state/2`.
    StateMismatch,
    /// The call's value limits, storage or deadline stopped it; the stop
    /// is carried as its portable record and the state is unchanged.
    Stopped(fsl_foundation::stop_record::StopRecord),
    /// The original allocation failure of a letter's own work; no
    /// partially advanced state is retained.
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    /// An invariant of the state broke.
    Fault(InternalFault),
}

/// Builds a clause-state internal fault.
pub(super) fn fault(invariant: &'static str) -> ClauseRefusal {
    ClauseRefusal::Fault(fsl_replay_base::fault::identity("clause-state", invariant))
}

/// The refusal of a kernel `stop` of the call: a cancellation as itself, any
/// other stop as its portable record.
pub(super) fn stopped(ctx: &EvalContext<'_>, stop: filament_exact::Stop) -> ClauseRefusal {
    match stop {
        filament_exact::Stop::Cancelled { cause } => ClauseRefusal::Cancelled(cause),
        other => match ctx.portable_stop(other, None) {
            Ok(record) => ClauseRefusal::Stopped(*record),
            Err(_) => fault("a-stop-of-the-call-is-portable"),
        },
    }
}

/// The refusal of a stream `stop`: every arm is carried as it is.
pub(super) fn stream(stop: StreamStop) -> ClauseRefusal {
    match stop {
        StreamStop::NativeConstruction(outcome) => {
            ClauseRefusal::NativeConstruction(NativeConstructionFailure::from_outcome(*outcome))
        }
        StreamStop::Incomplete(record) => ClauseRefusal::Stopped(*record),
        StreamStop::FamilyRetention {
            record: Some(record),
            ..
        } => ClauseRefusal::Stopped(*record),
        StreamStop::FamilyRetention {
            stop:
                filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes,
                }),
            ..
        } => ClauseRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
            requested: requested_bytes,
            location: None,
        }),
        StreamStop::FamilyRetention { .. } => fault("family-retention-stop-is-portable"),
        StreamStop::PopulationRefused { at, refusal } => ClauseRefusal::PopulationRefused {
            position: at.index(),
            refusal,
        },
    }
}

/// The refusal of a letter `stop` while a sample is read into its letter or
/// held: the stops a sample's own reading can return are carried; any other
/// arm is a broken invariant of that reading.
pub(super) fn letter(stop: LetterStop) -> ClauseRefusal {
    match stop {
        LetterStop::PopulationRefused { at, refusal } => ClauseRefusal::PopulationRefused {
            position: at.index(),
            refusal,
        },
        LetterStop::NativeConstruction(outcome) => {
            ClauseRefusal::NativeConstruction(NativeConstructionFailure::from_outcome(*outcome))
        }
        LetterStop::Incomplete(record) => ClauseRefusal::Stopped(*record),
        LetterStop::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
            requested,
        }) => ClauseRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
            requested,
            location: None,
        }),
        LetterStop::Encoding(refusal) => ClauseRefusal::Encoding(refusal),
        LetterStop::Fault(fault) => ClauseRefusal::Fault(fault),
        LetterStop::FamilyIncomplete(_)
        | LetterStop::WindowLimit(_)
        | LetterStop::Window(_)
        | LetterStop::Refused => fault("a-sample-reading-stops-only-on-its-own-work"),
    }
}
