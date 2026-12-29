// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed catalog classification of original codec failures (QSL-3899).

use filament_exact::{IntegerError, Stop};
use fsl_foundation::budget::OutputAdmissionFailure;
use fsl_foundation::value_wire::ValueWireError;
use fsl_foundation::Code;
use ix_trace_rs::implements;

use crate::shared_wire::diagnostic::stop_allocation_bytes;

use super::{CauseCodecError, EnvironmentFailure, IncompleteProjectionNativeFailure};

impl CauseCodecError {
    /// Borrow the actual request-owner denial, including nested native codecs.
    /// No native error is relabeled as a synthesized owner refusal.
    #[implements("FR-286-AC-43")]
    pub fn output_admission_failure(&self) -> Option<&OutputAdmissionFailure> {
        match self {
            Self::OutputAdmission(failure) | Self::IncompleteProjectionAdmission(failure) => {
                Some(failure)
            }
            _ => None,
        }
    }

    /// The kernel stop this failure carries, if it is one: a cancellation,
    /// deadline, value limit, storage bound or physical failure that arose
    /// under the caller's bounds.
    #[must_use]
    pub fn stop(&self) -> Option<&filament_exact::Stop> {
        match self {
            Self::ProofBasisIdentityCopy(stop)
            | Self::IdentityComparison(stop)
            | Self::Stopped(stop)
            | Self::ValueWire(ValueWireError::Stopped(stop)) => Some(stop),
            _ => None,
        }
    }

    /// The original physical allocator's byte request, if the native error
    /// supplies one. Capacity overflow, caller denial and element counts are
    /// not physical allocation requests and never acquire a fabricated size.
    #[implements("FR-286-AC-43")]
    pub fn native_allocation_requested(&self) -> Option<usize> {
        if self.catalog() != (Code::ResourceExhausted, "allocation-failed") {
            return None;
        }
        self.native_requested_bytes()
    }

    /// The catalog pair for the original typed failure. Structural codec
    /// failures retain their existing output-failure classification.
    #[implements("FR-286-AC-43")]
    pub fn catalog(&self) -> (Code, &'static str) {
        if let Some(failure) = self.output_admission_failure() {
            return crate::shared_wire::diagnostic::output_admission_catalog(failure);
        }
        if let Some(stop) = self.stop() {
            return crate::shared_wire::diagnostic::kernel_stop_catalog(stop);
        }
        let allocation = (Code::ResourceExhausted, "allocation-failed");
        let capacity = (Code::ResourceExhausted, "reservation-size-overflow");
        let invariant = (Code::RuntimeInvariant, "established-invariant-broken");
        match self {
            Self::ProofBasisIntegerCopy(IntegerError::Allocation { .. })
            | Self::ProofBasisAllocation { .. }
            | Self::IncompleteProjectionNative(IncompleteProjectionNativeFailure::Allocation {
                ..
            })
            | Self::IdentityRead(filament_exact::node_wire::NodeWireError::Allocation) => {
                allocation
            }
            Self::NodeComparisonAllocation(
                filament_contract_model::CheckedNodeComparisonError::Allocation { .. },
            ) => allocation,
            Self::NodeComparisonAllocation(
                filament_contract_model::CheckedNodeComparisonError::Budget(never),
            ) => match *never {},
            Self::PathAdmissionSizeOverflow
            | Self::ValueWire(ValueWireError::PathAdmissionSizeOverflow)
            | Self::IncompleteProjectionNative(IncompleteProjectionNativeFailure::Capacity {
                ..
            }) => capacity,
            Self::OutputAdmissionUnavailable => invariant,
            Self::Storage { failure, .. }
            | Self::ValueWire(ValueWireError::Storage { failure, .. }) => match failure {
                EnvironmentFailure::Limit(_) => {
                    (Code::ResourceExhausted, "insufficient-next-charge")
                }
                EnvironmentFailure::Refused(_) => (Code::OutputFailure, "output-failure"),
            },
            Self::Read(filament_canonical::ReadError::Allocation { .. })
            | Self::ValueWire(ValueWireError::Read(filament_canonical::ReadError::Allocation {
                ..
            }))
            | Self::Canonical(filament_canonical::Error::Allocation { .. })
            | Self::ValueWire(ValueWireError::Canonical(filament_canonical::Error::Allocation {
                ..
            })) => allocation,
            Self::OutputAdmission(_)
            | Self::IncompleteProjectionAdmission(_)
            | Self::IdentityComparison(_)
            | Self::ProofBasisIdentityCopy(_)
            | Self::Stopped(_)
            | Self::ValueWire(ValueWireError::Stopped(_)) => {
                unreachable!("owner denials and stops are classified above")
            }
            Self::ProofBasisIntegerCopy(IntegerError::Cancelled(cause)) => {
                crate::shared_wire::diagnostic::kernel_stop_catalog(&Stop::Cancelled { cause: *cause })
            }
            Self::ProofBasisIntegerCopy(IntegerError::Denied)
            | Self::ValueWire(_)
            | Self::Malformed(_)
            | Self::Digest(_)
            | Self::Integer(_)
            | Self::Empty(_)
            | Self::MissingIndex
            | Self::Read(_)
            | Self::Canonical(_)
            | Self::Shape(_)
            | Self::UnsupportedElement
            | Self::Unresolved(_)
            | Self::Value(_)
            | Self::Spelling(_)
            | Self::IncompleteProjection(_)
            | Self::IdentityRead(_)
            | Self::MissingHybridModel
            | Self::HybridIndex(_)
            | Self::HybridWire(_)
            | Self::HybridKind => (Code::OutputFailure, "output-failure"),
        }
    }

    test_support_public!(pub(crate),
    /// Borrow the original physical byte request, when the native error supplies
    /// one. Type-environment reservations retain their native units separately.
    #[implements("FR-286-AC-43")]
    fn native_requested_bytes(&self) -> Option<usize> {
        if let Some(stop) = self.stop() {
            return stop_allocation_bytes(stop);
        }
        match self {
            Self::ProofBasisIntegerCopy(IntegerError::Allocation { requested })
            | Self::ProofBasisAllocation { requested }
            | Self::IncompleteProjectionNative(
                IncompleteProjectionNativeFailure::Allocation { requested }
                | IncompleteProjectionNativeFailure::Capacity { requested },
            )
            | Self::NodeComparisonAllocation(
                filament_contract_model::CheckedNodeComparisonError::Allocation {
                    requested, ..
                },
            )
            | Self::Read(
                filament_canonical::ReadError::Allocation { requested }
                | filament_canonical::ReadError::ReservationDenied { requested },
            )
            | Self::ValueWire(ValueWireError::Read(
                filament_canonical::ReadError::Allocation { requested }
                | filament_canonical::ReadError::ReservationDenied { requested },
            ))
            | Self::Canonical(
                filament_canonical::Error::Allocation { requested }
                | filament_canonical::Error::ReservationDenied { requested },
            )
            | Self::ValueWire(ValueWireError::Canonical(
                filament_canonical::Error::Allocation { requested }
                | filament_canonical::Error::ReservationDenied { requested },
            )) => Some(*requested),
            _ => None,
        }
    }
    );
}
