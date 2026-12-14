// SPDX-License-Identifier: AGPL-3.0-or-later
//! [`SemanticCheckRefusal`]'s constructors, with the located internal faults.

use filament_exact::{IllTyped, IllTypedCause};
use filament_semantic_value::location::ExpressionLocation as Location;

use super::{CheckCause, KeyFault, SemanticCheckRefusal};
use crate::check::fault::internal;

impl SemanticCheckRefusal {
    pub(crate) fn from_type_check(
        location: &Location,
        failure: filament_semantic_value::declaration::TypeCheckError,
    ) -> Self {
        use filament_semantic_value::declaration::TypeCheckError;
        let cause = match failure {
            TypeCheckError::Refused(refusal) => return Self::from_ill_typed(location, refusal),
            TypeCheckError::Allocation(request) => CheckCause::TypeCheckAllocation(request),
            TypeCheckError::Capacity(request) => CheckCause::TypeCheckCapacity(request),
        };
        Self {
            location: location.clone(),
            cause: Box::new(cause),
        }
    }

    pub(crate) fn ill_typed(location: &Location, cause: IllTypedCause) -> Self {
        Self {
            location: location.clone(),
            cause: Box::new(CheckCause::IllTyped(cause)),
        }
    }

    /// A kernel type refusal as its FR-272 cause: an unordered enum ordering
    /// is `operator-ineligible`, every other incompatibility `type-mismatch`.
    pub(crate) fn from_ill_typed(location: &Location, refusal: IllTyped) -> Self {
        let cause = match refusal.cause {
            IllTypedCause::TypeMismatch
            | IllTypedCause::OperatorIneligible
            | IllTypedCause::AmbiguousLiteral => refusal.cause,
            IllTypedCause::UnorderedEnumOrdering => IllTypedCause::OperatorIneligible,
            IllTypedCause::DistinctTextProfiles
            | IllTypedCause::DistinctEnumDeclarations
            | IllTypedCause::IncompatibleDimensions
            | IllTypedCause::AffineUnitArithmetic
            | IllTypedCause::DistinctUnits
            | IllTypedCause::MalformedDecimalType
            | IllTypedCause::MalformedBoundedQuantityType
            | IllTypedCause::DistinctIeeeWidths
            | IllTypedCause::IeeeWithExactOperand
            | IllTypedCause::IeeeToNonRationalExact => IllTypedCause::TypeMismatch,
        };
        Self::ill_typed(location, cause)
    }
}

/// Builds a located semantic-keying fault.
pub(crate) fn semantic_key(location: &Location, fault: KeyFault) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::InternalFault(Box::new(fault))),
    }
}

/// Builds a located S3 stage fault.
pub(crate) fn semantic_stage(location: &Location, invariant: &'static str) -> SemanticCheckRefusal {
    semantic_key(location, KeyFault::StageFault(internal("S3", invariant)))
}
