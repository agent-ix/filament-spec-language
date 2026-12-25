// SPDX-License-Identifier: AGPL-3.0-or-later
//! Type-environment admission as a compiler stage outcome (ADR-013 T-4).
//!
//! The registry reports a reached [`TypeEnvironmentLimits`] ceiling as its
//! own [`EnvironmentLimit`], since it is a layer below the compiler's
//! diagnostics. A stage that admits a type environment reports that
//! ceiling as a stage limit (ADR-014 B-3) with no locus: the object types
//! come from an admitted domain package, not a source unit (FR-096).
//!
//! [`TypeEnvironmentLimits`]: filament_semantic_value::declaration::TypeEnvironmentLimits

use std::collections::BTreeMap;

use filament_exact::{PhysicalStop, Stop};
use filament_semantic_value::catalog::CatalogCode;
use fsl_foundation::diagnostic::{
    Code, LimitExceeded, StageFailure, ALLOCATION_FAILED, RESERVATION_SIZE_OVERFLOW,
};
use fsl_foundation::Setting;

use filament_semantic_value::declaration::{
    EnvironmentError, EnvironmentFailure, EnvironmentLimit, EnvironmentLimitKind,
    InvalidDeclaration,
};

/// A refusal raised while admitting the shared type-environment registry.
/// A kernel stop other than cancellation is kept whole, so a storage cause
/// retains the kernel's exact request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EnvironmentStageCause {
    /// The kernel refused a declaration.
    Declaration(InvalidDeclaration),
    /// The bounded kernel stopped the admission: a value limit, a storage
    /// bound, a failed allocation or an unrepresentable size.
    Stopped(Stop),
}

impl EnvironmentStageCause {
    /// The catalog code for a storage refusal, when this is one. Declaration
    /// refusals retain their kernel cause and are not reinterpreted here.
    pub fn storage_catalog_code(&self) -> Option<CatalogCode> {
        match self {
            Self::Stopped(Stop::Physical(PhysicalStop::Allocation { .. })) => {
                Some(ALLOCATION_FAILED)
            }
            Self::Stopped(Stop::Physical(PhysicalStop::Capacity { .. })) => {
                Some(RESERVATION_SIZE_OVERFLOW)
            }
            Self::Stopped(_) | Self::Declaration(_) => None,
        }
    }

    /// The structured storage payload: the requested bytes of an allocator
    /// denial, or the unrepresentable request of a size overflow.
    pub fn storage_catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        match self {
            Self::Stopped(Stop::Physical(PhysicalStop::Allocation { requested_bytes })) => Some(
                BTreeMap::from([("requested", format!("bytes:{requested_bytes}"))]),
            ),
            Self::Stopped(Stop::Physical(PhysicalStop::Capacity { requested })) => {
                Some(BTreeMap::from([("upstream", format!("{requested:?}"))]))
            }
            Self::Stopped(_) | Self::Declaration(_) => None,
        }
    }
}

/// `limit` as the stage limit it is: `ancestor_steps` is an edge count, the
/// types one conformance walk expands (`environment.ancestor_steps`).
pub fn stage_limit(limit: EnvironmentLimit) -> LimitExceeded {
    let setting = match limit.kind() {
        EnvironmentLimitKind::AncestorSteps => Setting::EnvironmentAncestorSteps,
    };
    LimitExceeded::new(setting, limit.configured_bound(), limit.actual())
}

/// `failure` as the admitting stage's failure: a refusal stays the
/// declaration's refusal, a denied or unrepresentable reservation is a refusal
/// too, a ceiling becomes its [`stage_limit`], cancellation
/// stays cancellation, and any other kernel stop stays the kernel's stop.
pub fn stage_failure(error: EnvironmentError) -> StageFailure<EnvironmentStageCause> {
    match error {
        EnvironmentError::Failure(EnvironmentFailure::Refused(invalid)) => {
            StageFailure::Refused(EnvironmentStageCause::Declaration(invalid))
        }
        EnvironmentError::Failure(EnvironmentFailure::Limit(limit)) => {
            StageFailure::Limit(stage_limit(limit))
        }
        // A denied or unrepresentable reservation is the admission's refusal
        // (FR-082-AC-10, FR-082-AC-11).
        EnvironmentError::Stopped(
            stop @ Stop::Physical(PhysicalStop::Allocation { .. } | PhysicalStop::Capacity { .. }),
        ) => StageFailure::Refused(EnvironmentStageCause::Stopped(stop)),
        EnvironmentError::Stopped(Stop::Cancelled { cause }) => StageFailure::Cancelled(cause),
        EnvironmentError::Stopped(stop) => StageFailure::Stopped(stop),
    }
}

/// The catalog code of a membership query (`TypeEnvironment::admits`) that
/// decided nothing. A denied reservation or a reservation-size overflow is
/// `resource_exhausted`, never a type refusal. The query refuses no
/// declaration and reaches no ceiling, so those here are the kernel breaking
/// its own contract.
pub fn membership_failure_code(error: &EnvironmentError) -> Code {
    match error {
        EnvironmentError::Stopped(Stop::Physical(_)) => Code::ResourceExhausted,
        EnvironmentError::Stopped(Stop::ValueLimit { .. })
        | EnvironmentError::Failure(EnvironmentFailure::Limit(_)) => Code::StageLimitExceeded,
        EnvironmentError::Stopped(Stop::Cancelled { .. } | Stop::Semantic(_))
        | EnvironmentError::Failure(EnvironmentFailure::Refused(_)) => Code::RuntimeInvariant,
    }
}

/// The catalog cause under [`membership_failure_code`] for a storage
/// failure; none for the others.
pub fn membership_failure_cause(error: &EnvironmentError) -> Option<&'static str> {
    match error {
        EnvironmentError::Stopped(Stop::Physical(PhysicalStop::Allocation { .. })) => {
            Some(ALLOCATION_FAILED.cause())
        }
        EnvironmentError::Stopped(Stop::Physical(PhysicalStop::Capacity { .. })) => {
            Some(RESERVATION_SIZE_OVERFLOW.cause())
        }
        _ => None,
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use filament_exact::Needed;

    fn allocation(requested_bytes: usize) -> EnvironmentError {
        EnvironmentError::Stopped(Stop::Physical(PhysicalStop::Allocation { requested_bytes }))
    }

    fn capacity() -> EnvironmentError {
        EnvironmentError::Stopped(Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        }))
    }

    /// A membership query's storage failures are `resource_exhausted` with
    /// their own causes, distinct from each other and from a type refusal.
    #[test]
    fn membership_storage_failures_are_resource_exhausted() {
        assert_eq!(
            membership_failure_code(&allocation(8)),
            Code::ResourceExhausted
        );
        assert_eq!(
            membership_failure_code(&capacity()),
            Code::ResourceExhausted
        );
        assert_eq!(
            membership_failure_cause(&allocation(8)),
            Some("allocation-failed")
        );
        assert_eq!(
            membership_failure_cause(&capacity()),
            Some("reservation-size-overflow")
        );
    }

    /// The ceiling maps to its stage limit kind with its bound and counter
    /// unchanged.
    #[test]
    fn each_ceiling_is_its_stage_limit() {
        assert_eq!(
            stage_limit(EnvironmentLimit::new(
                EnvironmentLimitKind::AncestorSteps,
                5,
                6
            )),
            LimitExceeded::new(Setting::EnvironmentAncestorSteps, 5, 6)
        );
    }

    /// FR-082-AC-10: a registry denial keeps the exact requested bytes.
    #[test]
    fn allocation_refusal_keeps_exact_amount() {
        let StageFailure::Refused(cause) = stage_failure(allocation(6)) else {
            panic!("allocator denial must remain a refusal")
        };
        assert_eq!(cause.storage_catalog_code(), Some(ALLOCATION_FAILED));
        assert_eq!(
            cause.storage_catalog_fields(),
            Some(BTreeMap::from([("requested", "bytes:6".to_owned())]))
        );
    }

    /// FR-082-AC-11: reservation-size overflow remains distinct from
    /// allocator denial.
    #[test]
    fn capacity_refusal_is_distinct_from_allocation() {
        let StageFailure::Refused(cause) = stage_failure(capacity()) else {
            panic!("reservation-size overflow must remain a refusal")
        };
        assert_eq!(
            cause.storage_catalog_code(),
            Some(RESERVATION_SIZE_OVERFLOW)
        );
    }

    /// Cancellation is never a refusal of the declarations.
    #[test]
    fn cancellation_stays_cancellation() {
        let cause = filament_exact::CancelCause::Requested;
        assert_eq!(
            stage_failure(EnvironmentError::Stopped(Stop::Cancelled { cause })),
            StageFailure::Cancelled(cause)
        );
    }
}
