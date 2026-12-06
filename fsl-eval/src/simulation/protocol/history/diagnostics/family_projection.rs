// SPDX-License-Identifier: AGPL-3.0-or-later
//! Controlled projection of the original boxed family under the request owner.

use ix_trace_rs::implements;

use filament_exact::ValueFundingError;
use filament_semantic_value::catalog::projection::{
    catalog_fields_with_funding, incomplete_fields_with_funding, undefined_record_with_funding,
    ProjectionUnavailable,
};
use fsl_foundation::budget::{admit_value_funding_request, DiagnosticStop};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::model::object_environment::ReferenceOrigins;

use super::super::admission::ProjectionStop;
use super::super::producer::Producers;
use crate::simulation::model::ModelKeyError;

/// This is a projection failure beside the ORIGINAL semantic stop. It is not
/// a substitute diagnostic cause and cannot be serialized as that cause.
/// No failure branch clones, boxes, formats or polls the original cause.
#[derive(Debug)]
pub(super) enum FamilyProjectionError {
    /// The original request owner's first recorded projection denial.
    Owner(ProjectionStop),
    /// The native projector's original physical/caller error.
    Native(ValueFundingError<ModelKeyError>),
    /// The native cause did not supply its controlled owner hook.
    Unavailable(ProjectionUnavailable),
}

/// Materialize only through the actual family owner's object-safe native hook.
/// The original evaluation point moves unchanged and is returned intact on
/// every projection failure. Already finalized nonfamily stops pass by move.
#[allow(
    clippy::result_large_err,
    reason = "Return the original boxed stop and its point without allocating after a failed projection"
)]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn project(
    original: DiagnosticEvaluation<ReferenceOrigins>,
    producers: &mut Producers<'_>,
) -> Result<
    DiagnosticEvaluation<ReferenceOrigins>,
    (
        DiagnosticEvaluation<ReferenceOrigins>,
        FamilyProjectionError,
    ),
> {
    match original {
        DiagnosticEvaluation::FamilyRefused {
            cause,
            location,
            locus,
        } => {
            let projected = producers.with_metadata_admission(|admission| {
                let fields = catalog_fields_with_funding(&*cause, &mut |request| {
                    admit_value_funding_request(
                        request,
                        admission,
                        &mut || ModelKeyError::Denied,
                        &mut || ModelKeyError::SizeOverflow,
                    )
                })?;
                let fields = match fields {
                    Ok(fields) => fields,
                    Err(original) => return Ok(Err(original)),
                };
                // Original CatalogCoded returns a static, allocation-free
                // pair. Admit its actual fixed dispatch before calling it.
                admission
                    .work(1)
                    .map_err(|_| ValueFundingError::Policy(ModelKeyError::Denied))?;
                Ok(Ok((cause.catalog_code(), fields)))
            });
            match flatten(projected) {
                Ok((code, fields)) => Ok(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ProjectedFamilyRefused { code, fields },
                    location,
                    locus,
                }),
                Err(original) => Err((
                    DiagnosticEvaluation::FamilyRefused {
                        cause,
                        location,
                        locus,
                    },
                    original,
                )),
            }
        }
        DiagnosticEvaluation::FamilyUndefined {
            cause,
            location,
            locus,
        } => {
            let projected = producers.with_metadata_admission(|admission| {
                undefined_record_with_funding(&*cause, &mut |request| {
                    admit_value_funding_request(
                        request,
                        admission,
                        &mut || ModelKeyError::Denied,
                        &mut || ModelKeyError::SizeOverflow,
                    )
                })
            });
            match flatten(projected) {
                Ok(record) => Ok(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ProjectedFamilyUndefined(record),
                    location,
                    locus,
                }),
                Err(original) => Err((
                    DiagnosticEvaluation::FamilyUndefined {
                        cause,
                        location,
                        locus,
                    },
                    original,
                )),
            }
        }
        DiagnosticEvaluation::FamilyIncomplete {
            cause,
            location,
            locus,
        } => {
            let projected = producers.with_metadata_admission(|admission| {
                let fields = incomplete_fields_with_funding(&*cause, &mut |request| {
                    admit_value_funding_request(
                        request,
                        admission,
                        &mut || ModelKeyError::Denied,
                        &mut || ModelKeyError::SizeOverflow,
                    )
                })?;
                let fields = match fields {
                    Ok(fields) => fields,
                    Err(original) => return Ok(Err(original)),
                };
                admission
                    .work(1)
                    .map_err(|_| ValueFundingError::Policy(ModelKeyError::Denied))?;
                Ok(Ok((cause.catalog_code(), fields, cause.occurrence_index())))
            });
            match flatten(projected) {
                Ok((code, fields, occurrence_index)) => Ok(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ProjectedFamilyIncomplete {
                        code,
                        fields,
                        occurrence_index,
                        source: cause,
                    },
                    location,
                    locus,
                }),
                Err(original) => Err((
                    DiagnosticEvaluation::FamilyIncomplete {
                        cause,
                        location,
                        locus,
                    },
                    original,
                )),
            }
        }
        // IncompleteCoded is a distinct native contract. In particular its
        // original unavailable index/None fields use their own hook above.
        original => Ok(original),
    }
}

/// Unwrap only the original projection owners; no semantic cause is replaced.
#[allow(
    clippy::result_large_err,
    reason = "Keep the original owner records without post-stop boxing"
)]
#[implements("FR-226-AC-13")]
fn flatten<T>(
    original: Result<
        Result<Result<T, ProjectionUnavailable>, ValueFundingError<ModelKeyError>>,
        ProjectionStop,
    >,
) -> Result<T, FamilyProjectionError> {
    original
        .map_err(FamilyProjectionError::Owner)?
        .map_err(FamilyProjectionError::Native)?
        .map_err(FamilyProjectionError::Unavailable)
}

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_foundation::diagnostic::LimitExceeded;
    use ix_trace_rs::trace;

    use super::super::super::source_tests::LIMITS;
    use super::*;

    fn original() -> DiagnosticEvaluation<ReferenceOrigins> {
        DiagnosticEvaluation::FamilyRefused {
            cause: Box::new(LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                7,
                u128::from(u64::MAX) + 17,
            )),
            location: None,
            locus: None,
        }
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    #[test]
    fn actual_original_fsl_family_uses_same_request_owner_at_exact_projection_bounds() {
        let request = Cancel::new();
        let _counting = request.count_charges();
        let owner = DiagnosticBudget::new(1_000_000, LIMITS, &request);
        let mut producers = Producers::new(&owner);
        let output = project(original(), &mut producers).unwrap_or_else(|_| {
            panic!("actual original FSL native hook projects under the real request owner")
        });
        let DiagnosticEvaluation::Stopped {
            cause:
                DiagnosticStop::ProjectedFamilyRefused {
                    code,
                    fields: Some(fields),
                },
            location: None,
            locus: None,
        } = output
        else {
            panic!("same original native pair and unlocated point");
        };
        assert_eq!(code.code(), "stage_limit_exceeded");
        assert_eq!(fields.get("bound"), Some("7"));
        assert_eq!(fields.get("actual"), Some("18446744073709551632"));
        let measured = owner.usage();
        assert!(measured.retained_bytes > 0 && measured.work_units > 0);
        assert_eq!(request.charges(), 0);
        for storage in [
            measured.retained_bytes - 1,
            measured.retained_bytes,
            measured.retained_bytes + 1,
        ] {
            let owner = DiagnosticBudget::new(storage, LIMITS, &request);
            let mut producers = Producers::new(&owner);
            let result = project(original(), &mut producers);
            assert_eq!(result.is_ok(), storage >= measured.retained_bytes);
            if let Err((
                DiagnosticEvaluation::FamilyRefused {
                    cause,
                    location: None,
                    locus: None,
                },
                FamilyProjectionError::Owner(ProjectionStop::Owned(BudgetStop::Limit(_))),
            )) = result
            {
                assert_eq!(cause.catalog_code().cause(), "input-bytes-exceeded");
            } else if storage < measured.retained_bytes {
                panic!("original family and original owner denial must both survive");
            }
        }
        for work in [
            0,
            measured.work_units - 1,
            measured.work_units,
            measured.work_units + 1,
        ] {
            let mut limits = LIMITS;
            limits.work_units = work;
            let owner = DiagnosticBudget::new(measured.retained_bytes, limits, &request);
            let mut producers = Producers::new(&owner);
            let result = project(original(), &mut producers);
            assert_eq!(result.is_ok(), work >= measured.work_units);
            if work < measured.work_units {
                assert!(matches!(
                    result,
                    Err((
                        DiagnosticEvaluation::FamilyRefused { .. },
                        FamilyProjectionError::Owner(ProjectionStop::Owned(
                            BudgetStop::Accounting(_)
                        ))
                    ))
                ));
            }
        }
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn original_family_is_not_replaced_by_projection_cancellation() {
        let owner = DiagnosticBudget::new(1_000_000, LIMITS, &Cancel::new());
        let mut producers = Producers::new(&owner);
        let original = original();
        owner.cancel(CancelCause::Requested);
        let stopped = project(original, &mut producers);
        assert!(matches!(
            stopped,
            Err((
                DiagnosticEvaluation::FamilyRefused {
                    location: None,
                    locus: None,
                    ..
                },
                FamilyProjectionError::Owner(ProjectionStop::Owned(BudgetStop::Cancelled(
                    CancelCause::Requested
                )))
            ))
        ));
        assert_eq!(owner.usage().retained_bytes, 0);
        assert_eq!(owner.usage().work_units, 0);
    }

    #[derive(Debug)]
    struct LegacyCause;
    impl filament_semantic_value::catalog::CatalogCoded for LegacyCause {
        fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
            fsl_foundation::diagnostic::ALLOCATION_FAILED
        }
        fn catalog_fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
            panic!("unavailable controlled hook must never call the legacy allocating getter")
        }
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    #[test]
    fn unavailable_native_projection_retains_original_box_without_legacy_fallback() {
        let owner = DiagnosticBudget::new(1_000_000, LIMITS, &Cancel::new());
        let mut producers = Producers::new(&owner);
        let original = DiagnosticEvaluation::FamilyRefused {
            cause: Box::new(LegacyCause),
            location: None,
            locus: None,
        };
        let (original, error) = match project(original, &mut producers) {
            Err(original) => original,
            Ok(_) => panic!("legacy capability must remain typed unavailable"),
        };
        assert!(matches!(error, FamilyProjectionError::Unavailable(_)));
        let DiagnosticEvaluation::FamilyRefused {
            cause,
            location: None,
            locus: None,
        } = original
        else {
            panic!("typed unavailable must not replace the original family");
        };
        assert_eq!(
            cause.catalog_code(),
            fsl_foundation::diagnostic::ALLOCATION_FAILED
        );
        assert_eq!(owner.usage().retained_bytes, 0);
    }
}
