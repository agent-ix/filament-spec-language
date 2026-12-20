// SPDX-License-Identifier: AGPL-3.0-or-later
//! Preparation failures of the native state observer.

use filament_exact::Stop;
use filament_semantic_value::object_closure::{ObjectClosureError, ObjectClosureRefusal};
use ix_trace_rs::implements;

use super::AdmissionFailure;

/// Why the state observer prepared no observation: an admission result, a
/// typed refusal of one of its stages, or the kernel stop of the caller's
/// bounds and storage. A stop is never a refusal: cancellation stays
/// cancellation.
#[derive(Debug, thiserror::Error)]
pub enum ObservationPreparationError {
    /// The observation admission result, with its data.
    #[error(transparent)]
    Native(#[from] AdmissionFailure),
    /// The complete Clock identity codec stopped for a reason that has no
    /// more specific local bridge.
    #[error(transparent)]
    ClockIdentity(#[from] crate::model::clock_reference::identity::IdentityError),
    /// The reference-origin installer or projection stopped.
    #[error(transparent)]
    Origins(#[from] crate::model::object_environment::ReferenceOriginProjectionError),
    /// The object closure refused the observed objects.
    #[error(transparent)]
    ObjectClosure(ObjectClosureRefusal),
    /// The caller's bounds or storage stopped preparation.
    #[error("state observation preparation stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for ObservationPreparationError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<ObjectClosureError> for ObservationPreparationError {
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn from(error: ObjectClosureError) -> Self {
        match error {
            ObjectClosureError::Invalid(refusal) => Self::ObjectClosure(refusal),
            ObjectClosureError::Stopped(stop) => Self::Stopped(stop),
        }
    }
}
