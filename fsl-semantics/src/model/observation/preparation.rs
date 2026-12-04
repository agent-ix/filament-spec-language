// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-owner preparation failures of the native state observer.

use ix_trace_rs::implements;

use super::AdmissionFailure;

/// The original state observer or the actual caller stopped preparation.
/// Denied is only an unwind marker: the same caller retains its first typed
/// budget/native stop. Allocation and arithmetic failure remain distinct.
#[derive(Debug, thiserror::Error)]
pub enum ObservationPreparationError {
    /// The original observation admission result, with its original data.
    #[error(transparent)]
    Native(#[from] AdmissionFailure),
    /// The original complete Clock identity codec stopped for a reason that
    /// has no more specific local bridge. Preserve its typed native record,
    /// including future non-exhaustive reader/writer failures, by move.
    #[error(transparent)]
    ClockIdentity(
        #[from]
        crate::model::clock_reference::identity::IdentityError<
            crate::model::object_environment::ReferenceOriginProjectionError,
        >,
    ),
    /// The original native field/identity copy failed. Capacity is not an
    /// allocator refusal or a guessed logical byte limit. A Policy marker
    /// retains the caller's first original construction stop separately.
    #[error("native identity copy failed: {0:?}")]
    IdentityCopy(filament_exact::IdentityCopyError<filament_exact::ReservationDenied>),
    /// The original reference-origin installer or projection stopped. Keep
    /// its complete native failure distinct from Clock and observation data.
    #[error(transparent)]
    Origins(#[from] crate::model::object_environment::ReferenceOriginProjectionError),
    /// The original native closure semantic, allocation or capacity failure.
    /// Caller errors return directly by move, leaving this caller arm empty.
    /// No late boxing, field formatting or cause reconstruction occurs.
    #[error(transparent)]
    ObjectClosure(
        filament_semantic_value::object_closure::ObjectClosureFundingRefusal<
            core::convert::Infallible,
        >,
    ),
    /// The caller retained its first original stop before this marker.
    #[error("state observation preparation admission denied")]
    Denied,
    /// A representable local reservation was refused by the allocator.
    #[error("state observation reservation failed for {requested} bytes")]
    Allocation {
        /// The exact native reservation requested, in bytes.
        requested: usize,
    },
    /// A local traversal or reservation size cannot be represented.
    #[error("state observation preparation size overflow")]
    SizeOverflow,
}

impl From<filament_semantic_value::object_closure::ObjectClosureFundingRefusal<Self>>
    for ObservationPreparationError
{
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn from(
        original: filament_semantic_value::object_closure::ObjectClosureFundingRefusal<Self>,
    ) -> Self {
        use filament_semantic_value::object_closure::ObjectClosureFundingRefusal as Failure;
        match original {
            Failure::Caller(original) => original,
            Failure::Invalid(original) => Self::ObjectClosure(Failure::Invalid(original)),
            Failure::Allocation { request } => Self::ObjectClosure(Failure::Allocation { request }),
            Failure::Capacity { request } => Self::ObjectClosure(Failure::Capacity { request }),
        }
    }
}

impl From<filament_exact::IdentityCopyError<filament_exact::ReservationDenied>>
    for ObservationPreparationError
{
    fn from(error: filament_exact::IdentityCopyError<filament_exact::ReservationDenied>) -> Self {
        Self::IdentityCopy(error)
    }
}
