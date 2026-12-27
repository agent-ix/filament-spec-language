// SPDX-License-Identifier: AGPL-3.0-or-later
//! Classify retained input owners without reducing their typed failures.

use super::*;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_foundation::Code;
use fsl_package_read::{BareClauseRefusal, BareSelectionFailure, BareUseProjectionRefusal};
use ix_trace_rs::implements;

#[implements("FR-752-AC-25", "FR-753-AC-11")]
pub(super) fn package_failure_catalog(error: &ModelBasedTestError) -> Option<CatalogCode> {
    Some(match error {
        ModelBasedTestError::Fault(original) => original.catalog_code(),
        ModelBasedTestError::UnsupportedValueBound { .. } => {
            code(Code::UnsupportedConstruct, "expression-form")
        }
        ModelBasedTestError::PackageClause { failure, .. } => match failure.as_ref() {
            super::super::PendingClauseForm::Use(original) => original.catalog_code(),
            super::super::PendingClauseForm::ReferenceExecutionUnavailable => {
                code(Code::RuntimeInvariant, "reference-execution-unavailable")
            }
            super::super::PendingClauseForm::Read(BareClauseRefusal::Pending { .. }) => {
                code(Code::UnknownRequiredFeature, "unsupported-feature")
            }
            super::super::PendingClauseForm::Read(BareClauseRefusal::Selection(original)) => {
                selection(original)
            }
            // A stop is the run's stop, not a package failure.
            super::super::PendingClauseForm::Read(BareClauseRefusal::Stopped(_)) => return None,
            super::super::PendingClauseForm::Stopped(_)
            | super::super::PendingClauseForm::Allocation { .. } => return None,
            super::super::PendingClauseForm::Fault(fault) => *fault,
            super::super::PendingClauseForm::Build(original) => {
                use fsl_semantics::source::PackageClauseRefusal as R;
                match original {
                    R::Profile(_) => code(Code::UnknownRequiredFeature, "unsupported-feature"),
                    R::Horizon(limit)
                    | R::Domains(fsl_semantics::family::ClassifyFailure::Limit(limit)) => {
                        code(Code::StageLimitExceeded, limit.kind().catalog_cause())
                    }
                    R::Domains(fsl_semantics::family::ClassifyFailure::Fault(fault)) => {
                        fault.catalog_code()
                    }
                    R::Domains(fsl_semantics::family::ClassifyFailure::Stopped(_)) => return None,
                    R::Arena | R::Shape | R::ClockBinding => {
                        code(Code::RuntimeInvariant, "established-invariant-broken")
                    }
                    R::Stopped(_) => return None,
                }
            }
        },
        ModelBasedTestError::PackageProjection { failure, .. } => match failure.as_ref() {
            BareUseProjectionRefusal::Use(original) => original.catalog_code(),
            BareUseProjectionRefusal::Selection(original) => selection(original),
        },
        ModelBasedTestError::PackageValueInput { failure, .. } => match failure.as_ref() {
            super::super::PendingPackageForm::InvalidBinding => {
                code(Code::InvalidModelBinding, "malformed-declaration")
            }
            super::super::PendingPackageForm::World(original) => selection(original),
            super::super::PendingPackageForm::Preparation(original) => {
                let (catalog, cause) = original.catalog();
                code(catalog, cause.unwrap_or(""))
            }
            super::super::PendingPackageForm::Form { .. } => {
                code(Code::UnknownRequiredFeature, "unsupported-feature")
            }
            _ => code(Code::RuntimeInvariant, "established-invariant-broken"),
        },
        _ => return None,
    })
}

impl CatalogCoded for ModelBasedTestError {
    fn catalog_fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
        None
    }

    #[implements("FR-752-AC-25", "FR-753-AC-11")]
    fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::RequestRefused(refusal) => CatalogCode::new(refusal.code, refusal.cause),
            failure => package_failure_catalog(failure)
                .unwrap_or_else(|| code(Code::RuntimeInvariant, "established-invariant-broken")),
        }
    }
}

impl CatalogCoded for super::super::PendingPackageForm {
    fn catalog_fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
        None
    }

    #[implements("FR-753-AC-11")]
    fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::InvalidBinding => code(Code::InvalidModelBinding, "malformed-declaration"),
            Self::World(original) | Self::Reward(original) => selection(original),
            Self::Preparation(original) => {
                let (catalog, cause) = original.catalog();
                code(catalog, cause.unwrap_or(""))
            }
            Self::Form { .. } => code(Code::UnknownRequiredFeature, "unsupported-feature"),
            _ => code(Code::RuntimeInvariant, "established-invariant-broken"),
        }
    }
}

#[implements("FR-753-AC-11")]
fn selection(original: &BareSelectionFailure) -> CatalogCode {
    match original {
        BareSelectionFailure::NativeJoin(original) => original.limit().map_or_else(
            || code(Code::InvalidPackage, "invalid-value"),
            |limit| code(Code::StageLimitExceeded, limit.kind().catalog_cause()),
        ),
        BareSelectionFailure::Unsupported(view)
        | BareSelectionFailure::FunctionParameterType { view, .. }
        | BareSelectionFailure::FunctionResultType { view, .. } => {
            let (catalog, cause) = view.catalog();
            CatalogCode::new(catalog, cause)
        }
        BareSelectionFailure::Identity(_) | BareSelectionFailure::Equality(_) => {
            code(Code::UnknownRequiredFeature, "unsupported-feature")
        }
        BareSelectionFailure::AmbiguousClaimName { .. } => {
            code(Code::InvalidPackage, "invalid-value")
        }
        BareSelectionFailure::Slot(_) => {
            code(Code::RuntimeInvariant, "established-invariant-broken")
        }
    }
}

fn code(code: Code, cause: &'static str) -> CatalogCode {
    CatalogCode::new(code.as_str(), cause)
}
