// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical conversion borrows the invocation's actual route resources.

use std::cell::{Cell, RefCell};

use crate::reference_budget::{NormalizationReferenceBudget, ReferenceResources};
use crate::reference_codec::ReferenceCodecError;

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

/// Write `value` as its run value under the route's context `ctx`. With no
/// codec a run encodes plain values only; a reference then refuses.
pub(crate) fn write_run_value(
    value: &filament_exact::Value,
    declarations: RunValueDeclarations<'_>,
    codec: Option<&crate::reference_codec::ReferenceCodec<'_, '_, '_>>,
    admission: Option<NormalizationReferenceBudget<'_>>,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<serde_json::Value, super::WriteStop> {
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
        ctx,
    )
    .map_err(|source| {
        super::WriteStop::Refusal(Box::new(super::super::RunRefusal::Reference(Box::new(
            ReferenceCodecError::Key {
                pointer: String::new(),
                source,
            },
        ))))
    })?;
    let mut resources = ReferenceResources::new(ctx.bounds(), ctx.builder());
    if let Some(owner) = admission {
        resources = resources.charging(owner);
    }
    match codec {
        Some(codec) => codec.encode_value_bytes(&written, resources, usize::MAX),
        None => crate::reference_codec::admit_native_value_bytes(&written, resources, usize::MAX),
    }
    .map_err(|cause| super::WriteStop::Refusal(reference_refusal(cause)))
}

/// A supplied argument's reference conversion charges each unit of codec work
/// to the call's supplied run as a descriptor query. The run's own stop is
/// kept here and reported in place of the codec's refusal.
pub(crate) struct SuppliedReferenceAdmission<'a> {
    run: RefCell<&'a mut filament_semantic_value::supplied_stop::SuppliedRun>,
    argument: usize,
    node: u64,
    stopped: Cell<Option<Box<filament_semantic_value::supplied_stop::SuppliedStop>>>,
}

impl<'a> SuppliedReferenceAdmission<'a> {
    pub(crate) fn new(
        run: &'a mut filament_semantic_value::supplied_stop::SuppliedRun,
        argument: usize,
        node: u64,
    ) -> Self {
        Self {
            run: RefCell::new(run),
            argument,
            node,
            stopped: Cell::new(None),
        }
    }

    /// Charge `units` of conversion work to the supplied run; `false` once the
    /// run stopped, its stop kept.
    pub(crate) fn charge(&self, units: u64) -> bool {
        use filament_semantic_value::supplied_stop::{SuppliedEvent, SuppliedLocus};
        let stopped = self.stopped.take();
        if stopped.is_some() {
            self.stopped.set(stopped);
            return false;
        }
        let mut run = self.run.borrow_mut();
        for _ in 0..units {
            if let Err(stop) = run.charge_conversion(
                self.argument,
                SuppliedEvent::DescriptorQuery,
                SuppliedLocus::Witness {
                    argument: self.argument,
                    position: self.node,
                },
            ) {
                self.stopped.set(Some(stop));
                return false;
            }
        }
        true
    }

    /// The supplied run's stop, if conversion work stopped it.
    pub(crate) fn into_stopped(self) -> Option<Box<filament_semantic_value::supplied_stop::SuppliedStop>> {
        self.stopped.into_inner()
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reference_codec::refusal::{
        reference_cancel_cause, reference_error_cause, reference_error_code, reference_error_pointer,
    };
    use crate::reference_codec::ReferenceFailure;
    use fsl_foundation::diagnostic::Code;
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
