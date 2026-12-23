// SPDX-License-Identifier: AGPL-3.0-or-later
//! The category and diagnostic of an operation refused by an admission
//! failure, which the analyze adapter and the runtime monitor write.

use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::exit_category_of;
use fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic;
use fsl_semantics::model::observation::AdmissionFailure;

/// The category of an operation refused by an admission `failure`, and its one
/// diagnostic with the failure's catalog code and cause.
pub fn admission_refusal(
    failure: &AdmissionFailure,
    message: String,
) -> (Category, OutcomeDiagnostic) {
    let (catalog, category, details) = match failure {
        AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
            let details = (!record.fields.is_empty()).then(|| {
                record
                    .fields
                    .iter()
                    .map(|(name, value)| ((*name).to_owned(), serde_json::json!(value)))
                    .collect()
            });
            (
                record.catalog,
                exit_category_of(&record.catalog).unwrap_or(Category::Refusal),
                details,
            )
        }
        AdmissionFailure::Fault(fault) => (fault.catalog_code(), fault.category(), None),
        AdmissionFailure::Stopped(stop) => {
            return stopped(
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop),
                message,
            );
        }
        AdmissionFailure::Recorded(record) => {
            return stopped(
                fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record),
                message,
            );
        }
    };
    let diagnostic = OutcomeDiagnostic::new(Some(catalog.cause()), catalog.code(), None, message)
        .with_details(details);
    (category, diagnostic)
}

/// A stop is the run's, never a refusal: it keeps its own catalog code, and
/// its category is the run being incomplete or the code's own.
fn stopped(
    (code, cause): (fsl_foundation::Code, &'static str),
    message: String,
) -> (Category, OutcomeDiagnostic) {
    let category =
        fsl_foundation::diagnostic::catalog_category(code.as_str()).unwrap_or(Category::Incomplete);
    let diagnostic = OutcomeDiagnostic::new(Some(cause), code.as_str(), None, message);
    (category, diagnostic)
}
