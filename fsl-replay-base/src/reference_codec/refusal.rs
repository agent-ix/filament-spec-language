// SPDX-License-Identifier: AGPL-3.0-or-later
//! The catalog code, cause, pointer and cancellation of a reference refusal.

use super::{ReferenceCodecError, ReferenceFailure};
use fsl_eval::simulation::model::ModelKeyError;
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

#[doc(hidden)]
pub fn catalog_error_code(
    cause: &fsl_package_read::reference_catalog::ReferenceCatalogError,
) -> Code {
    use fsl_package_read::reference_catalog::ReferenceCatalogError;
    match cause {
        ReferenceCatalogError::Allocation => Code::ResourceExhausted,
        ReferenceCatalogError::Denied(stop) => crate::shared_wire::diagnostic::kernel_stop_catalog(stop).0,
        ReferenceCatalogError::Projection(error) => match error.code {
            filament_contract_model::ExactTypeProjectionErrorCode::Stopped => error
                .stop
                .as_ref()
                .map_or(Code::RuntimeInvariant, |stop| {
                    crate::shared_wire::diagnostic::kernel_stop_catalog(stop).0
                }),
            filament_contract_model::ExactTypeProjectionErrorCode::UnsupportedExactType => {
                Code::UnknownRequiredFeature
            }
            filament_contract_model::ExactTypeProjectionErrorCode::UnknownNode
            | filament_contract_model::ExactTypeProjectionErrorCode::ForeignNode
            | filament_contract_model::ExactTypeProjectionErrorCode::UnavailableIdentityWitness
            | filament_contract_model::ExactTypeProjectionErrorCode::IncompleteIdentityWitness
            | filament_contract_model::ExactTypeProjectionErrorCode::MismatchedIdentityWitness
            | filament_contract_model::ExactTypeProjectionErrorCode::ConflictingIdentityWitness
            | filament_contract_model::ExactTypeProjectionErrorCode::UnresolvedSelectedDeclaration => Code::InvalidPackage,
        },
        ReferenceCatalogError::UnknownDeclaration
        | ReferenceCatalogError::ConflictingMapping
        | ReferenceCatalogError::ForeignModel => Code::ForeignReference,
    }
}

#[doc(hidden)]
pub fn catalog_error_cause(
    cause: &fsl_package_read::reference_catalog::ReferenceCatalogError,
) -> Option<&'static str> {
    match cause {
        fsl_package_read::reference_catalog::ReferenceCatalogError::Denied(stop) => {
            Some(crate::shared_wire::diagnostic::kernel_stop_catalog(stop).1)
        }
        fsl_package_read::reference_catalog::ReferenceCatalogError::Projection(error) => {
            Some(error.code.as_str())
        }
        fsl_package_read::reference_catalog::ReferenceCatalogError::Allocation => None,
        fsl_package_read::reference_catalog::ReferenceCatalogError::UnknownDeclaration
        | fsl_package_read::reference_catalog::ReferenceCatalogError::ConflictingMapping
        | fsl_package_read::reference_catalog::ReferenceCatalogError::ForeignModel => {
            Some("foreign-model-selection")
        }
    }
}

/// The catalog code of a codec refusal. A well-formed reference the selected
/// observation does not hold is a dangling reference, the one code its cause
/// `absent-target-in-complete-population` belongs to (FR-106).
#[implements("FR-940-AC-62")]
#[doc(hidden)]
pub fn reference_error_code(error: &ReferenceCodecError) -> Code {
    use fsl_semantics::model::observation::AdmissionFailure;
    match error {
        ReferenceCodecError::HelperUnavailable { .. } => Code::UnknownRequiredFeature,
        ReferenceCodecError::IdentityCopy { cause, .. } => key_code(cause),
        ReferenceCodecError::Universe { .. } => Code::RuntimeInvariant,
        ReferenceCodecError::Native { cause, .. } => match cause {
            AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
                Code::from_code(record.catalog.code()).unwrap_or(Code::InvalidRuntimeInput)
            }
            AdmissionFailure::Fault(_) => Code::RuntimeInvariant,
            AdmissionFailure::Stopped(stop) => {
                crate::shared_wire::diagnostic::kernel_stop_catalog(stop).0
            }
            AdmissionFailure::Recorded(record) => {
                crate::shared_wire::diagnostic::stop_record_catalog(record).0
            }
        },
        ReferenceCodecError::Refused { reason, .. } => match reason {
            ReferenceFailure::MalformedWire
            | ReferenceFailure::UnknownDeclaration
            | ReferenceFailure::MissingObservation
            | ReferenceFailure::InvalidIdentity
            | ReferenceFailure::MissingPopulation
            | ReferenceFailure::WrongPopulation => Code::InvalidRuntimeInput,
            ReferenceFailure::UnknownObject => Code::DanglingReference,
            ReferenceFailure::ForeignCatalog
            | ReferenceFailure::ForeignObservation
            | ReferenceFailure::IncompatibleUniverse => Code::ForeignReference,
            ReferenceFailure::DepthLimit => Code::ResourceExhausted,
        },
        ReferenceCodecError::Key { source, .. } => key_code(source),
        ReferenceCodecError::Transition { .. } => Code::InvalidRuntimeInput,
    }
}

#[implements("FR-940-AC-62")]
fn key_code(error: &ModelKeyError) -> Code {
    use filament_semantic_value::model_transition::TransitionCause;
    use filament_semantic_value::semantic_node::IdentityRefusal;
    use fsl_semantics::model::object_environment::ReferenceOriginProjectionError as OriginError;

    match error {
        ModelKeyError::Stopped(stop) => crate::shared_wire::diagnostic::stop_catalog(stop).0,
        ModelKeyError::SizeOverflow => Code::ResourceExhausted,
        ModelKeyError::Encoding(error) => match error {
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. } => {
                Code::ResourceExhausted
            }
            fsl_foundation::diagnostic::EncodingRefusal::Limit(_) => Code::StageLimitExceeded,
            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => {
                Code::UnknownRequiredFeature
            }
        },
        ModelKeyError::Unsupported(_) => Code::UnknownRequiredFeature,
        ModelKeyError::Fault(_) => Code::RuntimeInvariant,
        ModelKeyError::KernelFailure(failure) => {
            crate::shared_wire::diagnostic::kernel_stop_catalog(&failure.0).0
        }
        ModelKeyError::Origins(error) => match error {
            OriginError::Stopped(stop) => {
                crate::shared_wire::diagnostic::kernel_stop_catalog(stop).0
            }
            OriginError::Allocation { .. } | OriginError::SizeOverflow => Code::ResourceExhausted,
            OriginError::Unavailable { .. } => Code::WrongSnapshot,
            OriginError::InvalidPrefix { .. } => Code::RuntimeInvariant,
        },
        ModelKeyError::Transition(error) => match error.cause() {
            TransitionCause::NotCanonicalJson | TransitionCause::NullReceiver => {
                Code::InvalidRuntimeInput
            }
            TransitionCause::InputBytes { .. } => Code::StageLimitExceeded,
            TransitionCause::Allocation { .. } => Code::ResourceExhausted,
        },
        ModelKeyError::TransitionIdentity(error) => match error {
            IdentityRefusal::NonCanonical => Code::InvalidRuntimeInput,
            IdentityRefusal::InputBytes { .. } => Code::StageLimitExceeded,
            IdentityRefusal::Allocation { .. } => Code::ResourceExhausted,
        },
    }
}

#[doc(hidden)]
pub fn reference_error_pointer(error: &ReferenceCodecError) -> &str {
    match error {
        ReferenceCodecError::HelperUnavailable { pointer, .. }
        | ReferenceCodecError::IdentityCopy { pointer, .. }
        | ReferenceCodecError::Universe { pointer, .. }
        | ReferenceCodecError::Native { pointer, .. }
        | ReferenceCodecError::Transition { pointer, .. }
        | ReferenceCodecError::Refused { pointer, .. }
        | ReferenceCodecError::Key { pointer, .. } => pointer,
    }
}

#[doc(hidden)]
pub fn reference_error_cause(error: &ReferenceCodecError) -> Option<&'static str> {
    use fsl_semantics::model::observation::AdmissionFailure;
    match error {
        ReferenceCodecError::HelperUnavailable { .. } => Some("helper-unavailable"),
        ReferenceCodecError::Native { cause, .. } => match cause {
            AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
                Some(record.catalog.cause())
            }
            AdmissionFailure::Fault(_) => None,
            AdmissionFailure::Stopped(stop) => {
                Some(crate::shared_wire::diagnostic::kernel_stop_catalog(stop).1)
            }
            AdmissionFailure::Recorded(record) => {
                Some(crate::shared_wire::diagnostic::stop_record_catalog(record).1)
            }
        },
        ReferenceCodecError::Refused { reason, .. } => Some(match reason {
            ReferenceFailure::MalformedWire | ReferenceFailure::UnknownDeclaration => {
                "wrong-value-kind"
            }
            ReferenceFailure::ForeignCatalog => "foreign-model-selection",
            ReferenceFailure::ForeignObservation => "foreign-observation",
            ReferenceFailure::MissingObservation => "missing-observation",
            ReferenceFailure::UnknownObject => "absent-target-in-complete-population",
            ReferenceFailure::IncompatibleUniverse => "foreign-universe",
            ReferenceFailure::InvalidIdentity => "invalid-value",
            ReferenceFailure::MissingPopulation => "missing-member",
            ReferenceFailure::WrongPopulation => "wrong-role-mapping",
            ReferenceFailure::DepthLimit => "nesting-depth",
        }),
        ReferenceCodecError::IdentityCopy { .. }
        | ReferenceCodecError::Universe { .. }
        | ReferenceCodecError::Transition { .. }
        | ReferenceCodecError::Key { .. } => None,
    }
}

#[doc(hidden)]
pub fn reference_cancel_cause(error: &ReferenceCodecError) -> Option<filament_exact::CancelCause> {
    if let Some(filament_exact::Stop::Cancelled { cause }) = reference_kernel_stop(error) {
        return Some(*cause);
    }
    match reference_stop(error)? {
        record if record.cause == fsl_foundation::stop_record::StopCause::Cancelled => {
            Some(filament_exact::CancelCause::Requested)
        }
        record if record.cause == fsl_foundation::stop_record::StopCause::Deadline => {
            Some(filament_exact::CancelCause::Deadline)
        }
        _ => None,
    }
}

/// The stop record a reference conversion carries, if FSL holds one.
#[doc(hidden)]
pub fn reference_stop(
    error: &ReferenceCodecError,
) -> Option<&fsl_foundation::stop_record::StopRecord> {
    match error {
        ReferenceCodecError::Key {
            source: ModelKeyError::Stopped(stop),
            ..
        }
        | ReferenceCodecError::Native {
            cause: fsl_semantics::model::observation::AdmissionFailure::Recorded(stop),
            ..
        } => Some(stop),
        ReferenceCodecError::IdentityCopy {
            cause: ModelKeyError::Stopped(stop),
            ..
        } => Some(stop),
        ReferenceCodecError::IdentityCopy { .. } => None,
        ReferenceCodecError::HelperUnavailable { .. }
        | ReferenceCodecError::Universe { .. }
        | ReferenceCodecError::Key { .. }
        | ReferenceCodecError::Native { .. }
        | ReferenceCodecError::Refused { .. }
        | ReferenceCodecError::Transition { .. } => None,
    }
}

/// The kernel stop of a reference conversion's admission, if it stopped there.
#[doc(hidden)]
pub fn reference_kernel_stop(error: &ReferenceCodecError) -> Option<&filament_exact::Stop> {
    match error {
        ReferenceCodecError::Native {
            cause: fsl_semantics::model::observation::AdmissionFailure::Stopped(stop),
            ..
        } => Some(stop),
        _ => None,
    }
}
