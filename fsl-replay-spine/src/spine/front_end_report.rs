// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286: the category and diagnostics a stopped front-end operation
//! reports, read by the outcome document and the fence checkers.

use fsl_replay_base::outcome::diagnostic::OutcomeDiagnosticExt as _;
use filament_exact::CancelCause;
use filament_semantic_value::catalog::{Category, InternalFault};
use fsl_foundation::diagnostic::{Code, StageFailure};
#[cfg(feature = "filament-extraction")]
use fsl_foundation::diagnostic::Staged;

#[cfg(feature = "filament-extraction")]
use super::CheckedUnit;
use super::{CompileRefusal, FrontEndFailure};
use crate::outcome::diagnostic::OutcomeDiagnostic;
use crate::outcome::label::Operation;
use crate::outcome::spine_stage::SpineStage;

/// What a failed front-end operation reports.
#[doc(hidden)]
pub struct FrontEndReport {
    /// The stage that refused; absent for a cancel or a fault.
    #[doc(hidden)]
    pub stage: Option<SpineStage>,
    #[doc(hidden)]
    pub category: Category,
    #[doc(hidden)]
    pub diagnostics: Vec<OutcomeDiagnostic>,
}

/// The report of a `check` result: success carries no diagnostic.
#[cfg(feature = "filament-extraction")]
pub(crate) fn check_category_and_diagnostics(
    result: &Result<Staged<CheckedUnit>, FrontEndFailure>,
) -> (Category, Vec<OutcomeDiagnostic>) {
    match result {
        Ok(_) => (Category::Success, Vec::new()),
        Err(failure) => {
            let report = front_end_failure_report(Operation::Check, failure);
            (report.category, report.diagnostics)
        }
    }
}

/// The report of a front-end `operation`'s failure.
#[doc(hidden)]
pub fn front_end_failure_report(
    operation: Operation,
    failure: &FrontEndFailure,
) -> FrontEndReport {
    match failure {
        StageFailure::Refused(refusal) => FrontEndReport {
            stage: Some(refusal.stage()),
            category: refusal.code().category(),
            diagnostics: OutcomeDiagnostic::from_compile_refusal_diagnostics_for_operation(
                operation, refusal,
            ),
        },
        StageFailure::RefusedWithPayload(refusal, _) => FrontEndReport {
            stage: Some(refusal.stage()),
            category: refusal.code().category(),
            diagnostics: OutcomeDiagnostic::from_compile_refusal_diagnostics_for_operation(
                operation, refusal,
            ),
        },
        StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
            let refusal = CompileRefusal::Limit(limit.clone());
            FrontEndReport {
                stage: Some(refusal.stage()),
                category: Category::Incomplete,
                diagnostics: vec![OutcomeDiagnostic::from_compile_refusal_for_operation(
                    operation, &refusal,
                )],
            }
        }
        StageFailure::Cancelled(cause) => FrontEndReport {
            stage: None,
            category: Category::Incomplete,
            diagnostics: vec![cancelled_diagnostic(*cause)],
        },
        StageFailure::Stopped(stop) => {
            let (code, cause) = fsl_replay_base::shared_wire::diagnostic::stop_catalog(stop);
            FrontEndReport {
                stage: None,
                category: Category::Incomplete,
                diagnostics: vec![OutcomeDiagnostic::new(
                    Some(cause),
                    code.as_str(),
                    None,
                    format!("the operation stopped: {stop:?}"),
                )],
            }
        }
        StageFailure::Fault(fault) => FrontEndReport {
            stage: None,
            category: fault.category(),
            diagnostics: vec![fault_diagnostic(fault)],
        },
    }
}

/// The diagnostic of a cancelled operation: the cancel's cause.
#[doc(hidden)]
pub fn cancelled_diagnostic(cause: CancelCause) -> OutcomeDiagnostic {
    OutcomeDiagnostic::new(
        Some(match cause {
            CancelCause::Requested => "requested",
            CancelCause::Deadline => "deadline",
        }),
        Code::Cancelled.as_str(),
        None,
        "the operation was cancelled",
    )
}

/// The diagnostic of a broken internal invariant: the fault's catalog code.
#[doc(hidden)]
pub fn fault_diagnostic(fault: &InternalFault) -> OutcomeDiagnostic {
    OutcomeDiagnostic::new(
        Some(fault.catalog_code().cause()),
        fault.catalog_code().code(),
        None,
        format!(
            "internal invariant {} broken in {}",
            fault.invariant(),
            fault.stage()
        ),
    )
}
