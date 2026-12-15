// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original admitted-input failures retain their command catalog and bound.

use super::*;
use ix_trace_rs::implements;

/// Retain the original admission, limit or invariant class of an input that
/// could not rebuild from the admitted package.
#[implements("FR-1044-AC-16", "FR-940-AC-76")]
#[implements("FR-753-AC-11")]
pub(in crate::command) fn package_input_refusal(
    refusal: fsl_eval::simulation::model::PendingPackageForm,
    package: &str,
) -> RunCause {
    use fsl_eval::simulation::model::PendingPackageForm;
    let message = refusal.to_string();
    match refusal {
        PendingPackageForm::InvalidBinding => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::InvalidModelBinding,
            cause: Some("malformed-declaration".to_owned()),
            pointer: Some("/package".to_owned()),
            message,
        },
        PendingPackageForm::Preparation(failure) => preparation_cause(failure),
        PendingPackageForm::Task(fsl_package::TaskInputRefusal::Preparation(failure)) => {
            preparation_cause(failure.into())
        }
        PendingPackageForm::Task(fsl_package::TaskInputRefusal::Graph(failure)) => {
            preparation_cause(failure.into())
        }
        PendingPackageForm::Task(fsl_package::TaskInputRefusal::Codec(failure)) => {
            preparation_cause(failure.into())
        }
        PendingPackageForm::Task(fsl_package::TaskInputRefusal::Native(failure)) => {
            native_join_cause(failure)
        }
        PendingPackageForm::Task(fsl_package::TaskInputRefusal::Cancelled(cause)) => {
            RunCause::AnalyzePackage {
                code: fsl_foundation::Code::Cancelled,
                cause: Some(
                    match cause {
                        filament_exact::CancelCause::Requested => "requested",
                        filament_exact::CancelCause::Deadline => "deadline",
                    }
                    .to_owned(),
                ),
                pointer: None,
                message,
            }
        }
        PendingPackageForm::Task(failure) => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::InvalidRuntimeInput,
            cause: Some("invalid-value".to_owned()),
            pointer: None,
            message: failure.to_string(),
        },
        PendingPackageForm::Model(failure) => RunCause::AnalyzeRefused(Box::new(
            fsl_analyze::analyze::AnalyzeRefusal::Binding(failure),
        )),
        PendingPackageForm::World(failure) | PendingPackageForm::Reward(failure) => {
            let failure = match failure {
                fsl_package::BareSelectionFailure::NativeJoin(failure) => {
                    return native_join_cause(failure);
                }
                failure => failure,
            };
            let (code, cause) = match failure.into_view(package) {
                Ok(view) => {
                    let (code, cause) = view.catalog();
                    (
                        fsl_foundation::Code::from_code(code)
                            .unwrap_or(fsl_foundation::Code::RuntimeInvariant),
                        cause,
                    )
                }
                Err(fsl_package::SlotSelectionFailure::Fault(fault)) => {
                    let catalog = fault.catalog_code();
                    (fsl_foundation::Code::RuntimeInvariant, catalog.cause())
                }
                Err(
                    fsl_package::SlotSelectionFailure::MissingNode(_)
                    | fsl_package::SlotSelectionFailure::MalformedNode(_)
                    | fsl_package::SlotSelectionFailure::MissingMember { .. },
                ) => (
                    fsl_foundation::Code::RuntimeInvariant,
                    "established-invariant-broken",
                ),
            };
            RunCause::AnalyzePackage {
                code,
                cause: Some(cause.to_owned()),
                pointer: None,
                message,
            }
        }
        PendingPackageForm::Operations(failure) => {
            let catalog = failure
                .errors()
                .first()
                .map(|error| error.cause.catalog_code());
            RunCause::AnalyzePackage {
                code: catalog
                    .and_then(|catalog| fsl_foundation::Code::from_code(catalog.code()))
                    .unwrap_or(fsl_foundation::Code::RuntimeInvariant),
                cause: catalog.map(|catalog| catalog.cause().to_owned()),
                pointer: None,
                message,
            }
        }
        PendingPackageForm::Form { form, node } => RunCause::AnalyzeNotYetImplemented {
            member: "package",
            detail: format!(
                ": the {} form at {node:?} has no package form yet",
                form.name()
            ),
            locus: None,
        },
        PendingPackageForm::MultipleTimedPreconditions { node, count } => {
            RunCause::AnalyzeAmbiguousTimedPrecondition { node, count }
        }
        PendingPackageForm::MultipleTimedPostconditions { node, count } => {
            RunCause::AnalyzeAmbiguousTimedPostcondition { node, count }
        }
        refusal @ (PendingPackageForm::TimedProjection(_)
        | PendingPackageForm::ProbabilisticNodes(_)
        | PendingPackageForm::Probabilistic(_)
        | PendingPackageForm::SourceModel(_)) => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::RuntimeInvariant,
            cause: Some("established-invariant-broken".to_owned()),
            pointer: None,
            message: refusal.to_string(),
        },
    }
}

/// Preserve the original native first stop through the shared input boundary.
#[implements("FR-940-AC-67", "FR-940-AC-76")]
pub(in crate::command) fn preparation_cause(
    failure: fsl_package::input_preparation::InputPreparationFailure,
) -> RunCause {
    let (code, cause) = failure.catalog();
    let message = match failure.limit() {
        Some(limit) => format!(
            "stage_limit_exceeded: {}: {limit:?}; {failure:?}",
            limit.setting()
        ),
        None => match failure.stop() {
            Some(original) => format!("{failure}; {original:?}"),
            None => failure.to_string(),
        },
    };
    RunCause::AnalyzePackage {
        code,
        cause: cause.map(str::to_owned),
        pointer: None,
        message,
    }
}
