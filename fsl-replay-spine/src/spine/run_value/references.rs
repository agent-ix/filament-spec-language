// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical conversion borrows the invocation's actual accounting owners.

use filament_exact::{IntegerDecimalBudget, Reservation, ReservationDenied};
use fsl_eval::simulation::model::ModelKeyError;
use fsl_foundation::diagnostic::Code;

use crate::reference_budget::{NormalizationReferenceBudget, PhysicalReferenceBudget};
use crate::reference_codec::{ReferenceCodecError, ReferenceFailure};
use ix_trace_rs::implements;

pub(crate) fn catalog_refusal(
    cause: fsl_package_read::reference_catalog::ReferenceCatalogError,
) -> Box<super::super::RunRefusal> {
    Box::new(match cause {
        fsl_package_read::reference_catalog::ReferenceCatalogError::Normalization(cause) => {
            super::super::RunRefusal::ObjectEnvironment(Box::new(
                fsl_semantics::model::observation::normalization_limit_record(&cause),
            ))
        }
        cause => super::super::RunRefusal::ReferenceCatalog(Box::new(cause)),
    })
}

pub(crate) fn catalog_error_code(cause: &fsl_package_read::reference_catalog::ReferenceCatalogError) -> Code {
    use fsl_package_read::reference_catalog::ReferenceCatalogError;
    match cause {
        ReferenceCatalogError::Normalization(_) | ReferenceCatalogError::Allocation => {
            Code::ResourceExhausted
        }
        ReferenceCatalogError::Denied(_) => Code::StageLimitExceeded,
        ReferenceCatalogError::Projection(error) => match error.code {
            filament_contract_model::ExactTypeProjectionErrorCode::ExhaustedWork
            | filament_contract_model::ExactTypeProjectionErrorCode::ExhaustedStorage => {
                Code::StageLimitExceeded
            }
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

pub(crate) fn catalog_error_cause(
    cause: &fsl_package_read::reference_catalog::ReferenceCatalogError,
) -> Option<&'static str> {
    match cause {
        fsl_package_read::reference_catalog::ReferenceCatalogError::Normalization(cause) => Some(
            fsl_semantics::model::observation::normalization_limit_record(cause)
                .catalog
                .cause(),
        ),
        fsl_package_read::reference_catalog::ReferenceCatalogError::Denied(denied) => Some(match denied.kind {
            filament_contract_model::NativeJoinChargeKind::Work => "exhausted_work",
            filament_contract_model::NativeJoinChargeKind::Storage => "exhausted_storage",
        }),
        fsl_package_read::reference_catalog::ReferenceCatalogError::Projection(error) => Some(error.code.as_str()),
        fsl_package_read::reference_catalog::ReferenceCatalogError::Allocation => None,
        fsl_package_read::reference_catalog::ReferenceCatalogError::UnknownDeclaration
        | fsl_package_read::reference_catalog::ReferenceCatalogError::ConflictingMapping
        | fsl_package_read::reference_catalog::ReferenceCatalogError::ForeignModel => Some("foreign-model-selection"),
    }
}

pub(crate) fn reference_refusal(cause: ReferenceCodecError) -> Box<super::super::RunRefusal> {
    Box::new(match cause {
        ReferenceCodecError::Normalization { cause, .. } => {
            super::super::RunRefusal::ObjectEnvironment(Box::new(
                fsl_semantics::model::observation::normalization_limit_record(&cause),
            ))
        }
        cause => super::super::RunRefusal::Reference(Box::new(cause)),
    })
}

type RunValueDeclarations<'a> = (
    &'a filament_semantic_value::declaration::TypeEnvironment,
    &'a [filament_checked::model::scope::CheckedEnumBinding],
    &'a [filament_checked::model::scope::CheckedVariantType],
    Option<&'a filament_semantic_value::enumeration::EnumMemberIndex>,
);

/// With no catalog a run can encode plain values but must reject every reference.
#[derive(Default)]
struct PlainValueBudget(PhysicalReferenceBudget);

impl Reservation for PlainValueBudget {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.reserve(bytes)
    }
}

impl IntegerDecimalBudget for PlainValueBudget {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.0.work(units)
    }
}

impl fsl_eval::simulation::model::ModelKeyBudget for PlainValueBudget {
    fn integer(&mut self, _: &filament_exact::Integer) -> Result<(), ReservationDenied> {
        self.work(1)
    }
}

impl fsl_eval::simulation::model::RunValueBudget for PlainValueBudget {
    fn begin_reference(&mut self, _: &filament_exact::ObjectReference) -> Result<(), ModelKeyError> {
        Err(ModelKeyError::Unsupported("reference has no admitted normalization owner"))
    }
    fn end_reference(&mut self) {}
}

pub(crate) fn write_run_value(
    value: &filament_exact::Value,
    declarations: RunValueDeclarations<'_>,
    codec: Option<&crate::reference_codec::ReferenceCodec<'_, '_, '_>>,
    mut admission: Option<NormalizationReferenceBudget<'_>>,
    cancel: &filament_exact::Cancel,
) -> Result<serde_json::Value, super::WriteStop> {
    let mut plain = PlainValueBudget::default();
    let (types, enums, variants, enum_members) = declarations;
    let written = fsl_eval::simulation::model::run_value_bytes(
        value,
        fsl_eval::simulation::model::RunValueContext::new(
            types,
            enums,
            variants,
            enum_members,
            filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: u64::MAX,
            },
        ),
        match &mut admission {
            Some(owner) => owner,
            None => &mut plain,
        },
        cancel,
    );
    cancel.poll();
    if let Some(cause) = cancel.tripped() {
        return Err(super::WriteStop::Refusal(Box::new(
            super::super::RunRefusal::Cancelled(cause),
        )));
    }
    if let Some(refusal) = admission.as_mut().and_then(take_normalization_refusal) {
        return Err(super::WriteStop::Refusal(refusal));
    }
    let written = written.map_err(|source| {
        super::WriteStop::Refusal(Box::new(super::super::RunRefusal::Reference(Box::new(
            ReferenceCodecError::Key {
                pointer: String::new(),
                source,
            },
        ))))
    })?;
    let budget: &mut dyn IntegerDecimalBudget = match &mut admission {
        Some(owner) => owner,
        None => &mut plain,
    };
    let result = match codec {
        Some(codec) => codec.encode_value_bytes(&written, budget, cancel, usize::MAX),
        None => {
            crate::reference_codec::admit_native_value_bytes(&written, budget, cancel, usize::MAX)
        }
    };
    cancel.poll();
    if let Some(cause) = cancel.tripped() {
        return Err(super::WriteStop::Refusal(Box::new(
            super::super::RunRefusal::Cancelled(cause),
        )));
    }
    if let Some(refusal) = admission.as_mut().and_then(take_normalization_refusal) {
        return Err(super::WriteStop::Refusal(refusal));
    }
    result.map_err(|cause| super::WriteStop::Refusal(reference_refusal(cause)))
}

pub(crate) struct SuppliedReferenceAdmission<'a> {
    run: &'a mut filament_semantic_value::supplied_stop::SuppliedRun,
    argument: usize,
    node: u64,
    pub(crate) stopped: Option<Box<filament_semantic_value::supplied_stop::SuppliedStop>>,
    physical: PhysicalReferenceBudget,
}

impl<'a> SuppliedReferenceAdmission<'a> {
    pub(crate) fn new(
        run: &'a mut filament_semantic_value::supplied_stop::SuppliedRun,
        argument: usize,
        node: u64,
    ) -> Self {
        Self {
            run,
            argument,
            node,
            stopped: None,
            physical: PhysicalReferenceBudget::default(),
        }
    }
}
impl Reservation for SuppliedReferenceAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.physical.reserve(bytes)
    }
}
impl IntegerDecimalBudget for SuppliedReferenceAdmission<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        use filament_semantic_value::supplied_stop::{SuppliedEvent, SuppliedLocus};
        for _ in 0..units {
            if let Err(stop) = self.run.charge_conversion(
                self.argument,
                SuppliedEvent::DescriptorQuery,
                SuppliedLocus::Witness {
                    argument: self.argument,
                    position: self.node,
                },
            ) {
                self.stopped = Some(stop);
                return Err(ReservationDenied);
            }
        }
        Ok(())
    }
}

pub(crate) fn take_normalization_refusal(
    budget: &mut NormalizationReferenceBudget<'_>,
) -> Option<Box<super::super::RunRefusal>> {
    budget.take_normalization_failure().map(|cause| {
        Box::new(super::super::RunRefusal::ObjectEnvironment(Box::new(
            fsl_semantics::model::observation::normalization_limit_record(&cause),
        )))
    })
}

/// The catalog code of a codec refusal. A well-formed reference the selected
/// observation does not hold is a dangling reference, the one code its cause
/// `absent-target-in-complete-population` belongs to (FR-106).
#[implements("FR-940-AC-62")]
pub(crate) fn reference_error_code(error: &ReferenceCodecError) -> Code {
    use fsl_semantics::model::observation::AdmissionFailure;
    match error {
        ReferenceCodecError::HelperUnavailable { .. } => Code::UnknownRequiredFeature,
        ReferenceCodecError::IdentityCopy { cause, .. } => match cause {
            filament_exact::IdentityCopyError::Policy(source) => key_code(source),
            filament_exact::IdentityCopyError::Allocation { .. }
            | filament_exact::IdentityCopyError::Capacity { .. } => Code::ResourceExhausted,
        },
        ReferenceCodecError::Universe { .. } => Code::RuntimeInvariant,
        ReferenceCodecError::Normalization { cause, .. } => Code::from_code(
            fsl_semantics::model::observation::normalization_limit_record(cause)
                .catalog
                .code(),
        )
        .unwrap_or(Code::ResourceExhausted),
        ReferenceCodecError::Native { cause, .. } => match cause {
            AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
                Code::from_code(record.catalog.code()).unwrap_or(Code::InvalidRuntimeInput)
            }
            AdmissionFailure::Fault(_) => Code::RuntimeInvariant,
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
        ModelKeyError::Cancelled(_) => Code::Cancelled,
        ModelKeyError::Denied | ModelKeyError::SizeOverflow => Code::ResourceExhausted,
        ModelKeyError::Encoding(error) => match error {
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. } => Code::ResourceExhausted,
            fsl_foundation::diagnostic::EncodingRefusal::Limit(_) => Code::StageLimitExceeded,
            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => Code::UnknownRequiredFeature,
        },
        ModelKeyError::Unsupported(_) => Code::UnknownRequiredFeature,
        ModelKeyError::Fault(_) => Code::RuntimeInvariant,
        ModelKeyError::Origins(error) => match error {
            OriginError::Denied | OriginError::Allocation { .. } | OriginError::SizeOverflow => {
                Code::ResourceExhausted
            }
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

pub(crate) fn reference_error_pointer(error: &ReferenceCodecError) -> &str {
    match error {
        ReferenceCodecError::HelperUnavailable { pointer, .. }
        | ReferenceCodecError::Normalization { pointer, .. }
        | ReferenceCodecError::IdentityCopy { pointer, .. }
        | ReferenceCodecError::Universe { pointer, .. }
        | ReferenceCodecError::Native { pointer, .. }
        | ReferenceCodecError::Transition { pointer, .. }
        | ReferenceCodecError::Refused { pointer, .. }
        | ReferenceCodecError::Key { pointer, .. } => pointer,
    }
}

#[doc(hidden)]
pub fn reference_helper_details(
    error: &ReferenceCodecError,
) -> Option<(&'static str, &'static str)> {
    let ReferenceCodecError::HelperUnavailable {
        helper, tracking, ..
    } = error
    else {
        return None;
    };
    let helper = match helper {
        crate::ReferenceHelper::RationalConstruction => "rational-construction",
    };
    Some((helper, *tracking))
}

pub(crate) fn reference_error_cause(error: &ReferenceCodecError) -> Option<&'static str> {
    use fsl_semantics::model::observation::AdmissionFailure;
    match error {
        ReferenceCodecError::HelperUnavailable { .. } => Some("helper-unavailable"),
        ReferenceCodecError::Normalization { .. } => Some("normalization-limit"),
        ReferenceCodecError::Native { cause, .. } => match cause {
            AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
                Some(record.catalog.cause())
            }
            AdmissionFailure::Fault(_) => None,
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

pub(crate) fn reference_cancel_cause(
    error: &ReferenceCodecError,
) -> Option<filament_exact::CancelCause> {
    match error {
        ReferenceCodecError::Key {
            source: ModelKeyError::Cancelled(cause),
            ..
        }
        | ReferenceCodecError::IdentityCopy {
            cause: filament_exact::IdentityCopyError::Policy(ModelKeyError::Cancelled(cause)),
            ..
        } => Some(*cause),
        ReferenceCodecError::HelperUnavailable { .. }
        | ReferenceCodecError::Normalization { .. }
        | ReferenceCodecError::IdentityCopy { .. }
        | ReferenceCodecError::Universe { .. }
        | ReferenceCodecError::Key { .. }
        | ReferenceCodecError::Native { .. }
        | ReferenceCodecError::Refused { .. }
        | ReferenceCodecError::Transition { .. } => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-277-AC-15")]
    #[test]
    fn unavailable_rational_helper_keeps_its_typed_tracking_and_nested_member() {
        let error = ReferenceCodecError::HelperUnavailable {
            helper: crate::ReferenceHelper::RationalConstruction,
            tracking: "QSL-3916",
            pointer: "/task_product/queue_bounds/1/interarrival".to_owned(),
        };
        assert_eq!(reference_error_code(&error), Code::UnknownRequiredFeature);
        assert_eq!(reference_error_cause(&error), Some("helper-unavailable"));
        assert_eq!(reference_cancel_cause(&error), None);
        let refusal = crate::spine::RunRefusal::Reference(Box::new(error));
        assert_eq!(refusal.code(), Code::UnknownRequiredFeature);
        assert_eq!(
            refusal.details(),
            serde_json::json!({
                "path": "/task_product/queue_bounds/1/interarrival",
                "helper": "rational-construction",
                "tracking": "QSL-3916",
            })
            .as_object()
            .cloned(),
        );
    }

    #[trace("FR-940-AC-62")]
    #[test]
    fn observation_membership_refusals_keep_their_code_cause_and_member_pointer() {
        for (reason, code, cause) in [
            (
                ReferenceFailure::MissingObservation,
                Code::InvalidRuntimeInput,
                "missing-observation",
            ),
            (
                ReferenceFailure::ForeignObservation,
                Code::ForeignReference,
                "foreign-observation",
            ),
            (
                ReferenceFailure::UnknownObject,
                Code::DanglingReference,
                "absent-target-in-complete-population",
            ),
        ] {
            let error = ReferenceCodecError::Refused {
                reason,
                pointer: "/receiver/identity".to_owned(),
            };
            assert_eq!(reference_error_code(&error), code);
            assert_eq!(reference_error_cause(&error), Some(cause));
            assert_eq!(reference_error_pointer(&error), "/receiver/identity");
            assert_eq!(reference_cancel_cause(&error), None);
        }
    }
}
