// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rank-0 state-graph result data shared by engine settlement and envelopes.

use filament_checked::model::state_graph::PredicateRole;
use filament_exact::{Bounds, CancelCause, Stop, StorageBudget};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_eval::simulation::StateKey;
use fsl_eval::temporal::UndefinedCause;
use ix_trace_rs::implements;

use super::{RetainedOutput, SharedOutput};
use crate::result::terminal_data::IncompleteCause;
use fsl_foundation::stop_record::{StopCause, StopRecord};

/// How an exploration ended (FR-167).
#[derive(Debug)]
pub enum RunEnd {
    /// The frontier emptied.
    Completed,
    /// A limit or a cancellation stopped the run.
    Stopped(StopRecord),
    /// A semantic incomplete result that did not stop on a common bound.
    Incomplete(IncompleteCause),
    /// The same original stop retained by sibling instances and terminal rows.
    StoppedShared {
        /// The original stop record in request-admitted storage.
        stop: SharedOutput<StopRecord>,
    },
    /// The same semantic incomplete result retained by sibling instances.
    IncompleteShared {
        /// The original semantic cause in request-admitted storage.
        cause: SharedOutput<IncompleteCause>,
    },
}

impl RunEnd {
    /// Admit one original stop for sharing, retaining an already shared handle
    /// without allocating or charging the request again. Completed ends stay inline.
    ///
    /// # Errors
    /// Returns the untouched native end and the actual admission failure.
    #[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Admission denial returns the original native end without allocation"
    )]
    pub fn try_into_shared(
        self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, (Self, Stop)> {
        match self {
            Self::Stopped(stop) => {
                let observed = match stop.cause {
                    StopCause::Cancelled => Some(CancelCause::Requested),
                    StopCause::Deadline => Some(CancelCause::Deadline),
                    StopCause::ValueLimit
                    | StopCause::StorageLimit
                    | StopCause::SearchLimit
                    | StopCause::LiveFrames
                    | StopCause::InputLimit => None,
                };
                let retained = if observed.is_some() && bounds.cancel().cause() == observed {
                    RetainedOutput::admit_observed_stop(stop, storage)
                } else {
                    RetainedOutput::admit(stop, bounds, storage)
                };
                retained
                    .map(|stop| Self::StoppedShared { stop })
                    .map_err(|(stop, failure)| (Self::Stopped(stop), failure))
            }
            Self::Incomplete(cause) => RetainedOutput::admit(cause, bounds, storage)
                .map(|cause| Self::IncompleteShared { cause })
                .map_err(|(cause, failure)| (Self::Incomplete(cause), failure)),
            end => Ok(end),
        }
    }

    #[cfg(test)]
    pub(crate) fn shared_cause_bytes() -> usize {
        super::shared_storage_bytes::<RetainedOutput<IncompleteCause>>()
    }

    #[cfg(test)]
    pub(crate) fn shared_stop_bytes() -> usize {
        super::shared_storage_bytes::<RetainedOutput<StopRecord>>()
            .max(super::shared_storage_bytes::<RetainedOutput<IncompleteCause>>())
    }
}

/// FSpec FR-391's `where` and `cause` of an undefined evaluation of a claim
/// predicate or of one of the subject's expressions (ADR-022 GV-7).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GraphUndefined {
    /// The claim predicate that has no value; absent for an undefined
    /// transition guard, terminal predicate, or state constraint (FR-170).
    pub predicate: Option<PredicateRole>,
    /// The transition whose guard has no value, when this names a guard.
    pub transition: Option<filament_semantic_value::model_transition::ModelTransition>,
    /// The `filament.simulation.state-key/v1` state key of the node.
    pub state_key: StateKey,
    /// The expression with no value, when the evaluator located it.
    pub locus: Option<Location>,
    /// The catalogued reason.
    pub cause: UndefinedCause,
}

impl GraphUndefined {
    /// Whether `found` is this evaluation's cause. FSpec FR-391 writes a cause
    /// as its catalogued reason only, so two causes agree when their reasons
    /// do; a family record's `fields` are not on the wire.
    #[must_use]
    pub fn has_cause(&self, found: &UndefinedCause) -> bool {
        crate::shared_wire::diagnostic::undefined_reason(&self.cause)
            == crate::shared_wire::diagnostic::undefined_reason(found)
    }
}
